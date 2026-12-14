"""Rebuild the numerical tables and run independent checks.

Run without switches for the main tables and the two reliability extensions.
Use --paired for the matched source runs, --stim for full Clifford simulations and --figures for the vector plots.
--controls checks the matched shuffle by directed arithmetic. --herald DATA
recalculates the timing control from two existing experimental ZIP files.
--faults repeats the longer Monte Carlo calculation. No step downloads data.
"""

from __future__ import annotations

import argparse
import csv
import hashlib
import json
import math
import os
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

if not __debug__:
    raise RuntimeError("Remove -O. The checks require Python assertions.")
sys.dont_write_bytecode = True
BASE = Path(__file__).resolve().parent
sys.path.insert(0, str(BASE / "code"))
CORE = {
    "chsh",
    "circuit_traces",
    "contamination",
    "correlations",
    "delivery",
    "erase_upper",
    "erasure",
    "feedback",
    "lengths",
    "menu",
    "trajectories",
    "minimax",
    "packets",
    "power",
    "selection",
    "single",
    "single_pilot",
    "small_buffer",
    "branches",
    "delay_controls",
    "separation",
}
FLOAT_TOLERANCES = {"power.csv": 2e-8, "selection.csv": 2e-9}


def compare_file(a, b):
    with a.open(encoding="utf-8", newline="") as fa, b.open(encoding="utf-8", newline="") as fb:
        left, right = list(csv.reader(fa)), list(csv.reader(fb))
    if left == right:
        print(f"  {a.name}   {len(left) - 1} rows matched")
        return
    if a.name not in FLOAT_TOLERANCES or len(left) != len(right) or left[0] != right[0]:
        raise ArithmeticError(f"Table mismatch in {a.name}")
    worst = 0.0
    for x, y in zip(left[1:], right[1:]):
        assert len(x) == len(y) == len(left[0]) and x[0] == y[0]
        for xx, yy in zip(x[1:], y[1:]):
            error = abs(float(xx) - float(yy))
            assert math.isfinite(error) and error <= FLOAT_TOLERANCES[a.name]
            worst = max(worst, error)
    print(f"  {a.name}   maximum floating point difference {worst:g}")


def run(script, *args, dest=None):
    proc = subprocess.run(
        [sys.executable, "-B", str(script), *(str(x) for x in args)],
        cwd=script.parent,
        check=True,
        stdout=subprocess.PIPE,
        env={**os.environ, "PYTHONUTF8": "1"},
    )
    if dest is not None:
        dest.write_bytes(proc.stdout)
    else:
        print(f"  {script.name} finished")


def check_tables(work, refresh):
    import generate_data

    original = generate_data.DATA
    target = work / "tables"
    target.mkdir()
    expected = {s + ".csv" for s in CORE}
    assert {p.name for p in original.glob("*.csv")} == expected | {
        "gate_faults.csv",
        "paired_runs.csv",
    }
    try:
        generate_data.DATA = target
        generate_data.main()
    finally:
        generate_data.DATA = original
    assert {f.name for f in target.glob("*.csv")} == expected
    for name in sorted(expected):
        if refresh:
            (original / name).write_bytes((target / name).read_bytes())
        else:
            compare_file(original / name, target / name)
    for name in ("adaptive_veto", "high_confidence"):
        folder = BASE / "extras" / "reliability"
        out = work / (name + ".csv")
        run(folder / (name + ".py"), dest=out)
        compare_file(folder / out.name, out)


def digest(folder):
    for line in (folder / "SHA256SUMS").read_text(encoding="utf8").splitlines():
        if line.strip():
            h, name = line.split(maxsplit=1)
            assert hashlib.sha256((folder / name.strip()).read_bytes()).hexdigest() == h, name


def check_control(original, result):
    assert {f.name for f in result.iterdir()} == {f.name for f in original.iterdir()}
    for path in sorted(original.iterdir()):
        fresh = result / path.name
        if path.suffix == ".json":
            assert json.loads(path.read_text(encoding="utf8")) == json.loads(
                fresh.read_text(encoding="utf8")
            ), path
            print(f"  {path.name} matched")
        else:
            compare_file(path, fresh)


def hard_checks(work, refresh, stim):
    # Recompute all delivery laws by default. Regenerating every upstream
    # lag comparison and the separate backward audit is slower.
    cold = BASE / "confirmed"
    enc = BASE / "encoded"
    pilots = ("deadline_errors.csv", "exact_den60.csv", "exact_den45.csv", "exact_den40.csv")
    if refresh:
        run(cold / "deadline_bounds.py", "--out", work / pilots[0])
        run(
            cold / "interval_bounds.py",
            "--refresh",
            "--data",
            work,
            "--out",
            work / "interval_results.csv",
        )
        for f in pilots:
            compare_file(cold / f, work / f)
        run(cold / "reverse_margin.py", "--data", work)
        compare_file(cold / "reverse_margin.csv", work / "reverse_margin.csv")
    else:
        for f in pilots:
            (work / f).write_bytes((cold / f).read_bytes())
        run(cold / "interval_bounds.py", "--data", work, "--out", work / "interval_results.csv")
    run(
        cold / "hard_buffer_bounds.py",
        "--pilot",
        work / pilots[0],
        "--out",
        work / "hard_buffer.csv",
    )
    for f in ("interval_results.csv", "hard_buffer.csv"):
        compare_file(cold / f, work / f)
    if stim:
        run(cold / "test_blind_buffer.py", "--out", work / "buffer_replays.csv")
        compare_file(cold / "buffer_replays.csv", work / "buffer_replays.csv")
    run(enc / "test_golay_soft.py")
    run(enc / "encoded_table.py", "--data", work, "--out", work / "encoded.csv")
    compare_file(enc / "encoded.csv", work / "encoded.csv")
    run(enc / "Extensions" / "destructive.py", "--data", work, "--out", work / "destructive.csv")
    compare_file(enc / "Extensions" / "destructive.csv", work / "destructive.csv")


def compare_arms(work, paired, workers):
    import ablation

    print("  pilot clock", ablation.test_switch(), flush=True)
    group = BASE / "ablation" / "group"
    weights = BASE / "ablation" / "weights"
    run(BASE / "ablation" / "thresholds.py")
    run(BASE / "ablation" / "bit_interval.py")
    run(group / "script_arm.py", "--out", work)
    run(group / "test_script_arm.py")
    run(group / "exact_frame.py", "--out", work)
    for table in ("script_arm.csv", "credited_frame.csv", "exact_frame.csv"):
        compare_file(group / table, work / table)
    result = work / "weights.txt"
    run(weights / "weights.py", dest=result)
    assert (
        result.read_text(encoding="utf8").splitlines()
        == (weights / "expected.txt").read_text(encoding="utf8").splitlines()
    )
    print("  rounded and frozen weights matched", flush=True)
    if paired:
        run(
            BASE / "code" / "paired_runs.py",
            "--workers",
            workers,
            "--out",
            work / "paired_runs.csv",
        )
        compare_file(BASE / "data" / "paired_runs.csv", work / "paired_runs.csv")


def check_bell():
    import bell_scan

    s = bell_scan.model_record(4096, 8)
    rows = bell_scan.analyze(s)
    assert len(rows) == 14 and rows[7][1] == 1091 and rows[7][3] == 864
    for h in bell_scan.LAGS:
        edges = bell_scan.edges(len(s), h)
        assert len({i for pair in edges for i in pair}) == 2 * len(edges)
        assert len(bell_scan.edges(30, h)) >= 4
        assert (
            sum(bell_scan.reference(i) and not bell_scan.reference(i + h) for i in range(15)) == 4
        )
        m, k, tail = bell_scan.exact_power(4096, h, bell_scan.F(19, 20))[:3]
        assert tail <= bell_scan.ALPHA / 14 < bell_scan.upper_tail(m, k - 1, bell_scan.F(3, 4))
    return dict(comparisons=rows[7][1], threshold=rows[7][3], lags=len(rows))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument(
        "--figures",
        action="store_true",
        help="rebuild the manuscript figures and companion plots",
    )
    p.add_argument(
        "--stim", action="store_true", help="run the optional 2048-qubit stabilizer checks"
    )
    p.add_argument(
        "--controls",
        action="store_true",
        help="recompute the matched controls for five settings",
    )
    p.add_argument(
        "--herald",
        type=Path,
        metavar="DATA",
        help="directory of the two source ZIPs for the separate timing control",
    )
    p.add_argument("--faults", action="store_true", help="repeat the six sets of 8192 fault runs")
    p.add_argument(
        "--paired", action="store_true", help="repeat all matched trials of the two sources"
    )
    p.add_argument("--workers", type=int, default=2, help="worker count for --faults and --paired")
    p.add_argument(
        "--refresh",
        action="store_true",
        help="replace the twenty-one generated core tables instead of comparing them",
    )
    p.add_argument(
        "--pilots",
        action="store_true",
        help="rebuild all calibration and reverse-time tables for the confirmed receiver",
    )
    p.add_argument(
        "--columns", action="store_true", help="simulate the two encoded Pauli-column histories"
    )
    args = p.parse_args()
    if args.workers <= 0:
        p.error("--workers must be positive")
    import feedback_example
    import test_receiver
    from test_circuits import verify
    from test_online import conditional, feedback
    from test_phase import ordering, stopping
    from test_selection import curves, operators

    print("Independent finite checks")
    for check in (ordering, stopping, conditional, feedback, operators, curves, check_bell):
        print(" ", check.__name__, check(), flush=True)
    print("  circuits", verify(tableau=args.stim), flush=True)
    print("  unified", test_receiver.check(args.stim), flush=True)
    history = feedback_example.run()
    assert [row[3] for row in history] == [0, 0, 245, 242]
    if args.stim:
        assert feedback_example.run(tableau=True) == history
    print("  feedback", history, flush=True)
    model = BASE / "controls" / "MatchedControl"
    herald = BASE / "controls" / "HeraldAlignment"
    digest(model)
    digest(herald)
    with TemporaryDirectory(prefix="distillation-check-") as tmp:
        work = Path(tmp)
        check_tables(work, args.refresh)
        compare_arms(work, args.paired, args.workers)
        if args.paired and args.stim:
            from receiver import simulate

            trial = dict(
                source="bit", controller="pilot", seed=2503, policy=190, readout=0.01, copies=9
            )
            reference = simulate(32768, tableau=False, **trial)
            replay = simulate(32768, tableau=True, **trial)
            assert reference == replay and replay["total"] == 198 and replay["incorrect"] == 0
            print("  pilot and Stim matched on all 32 frames", flush=True)
        hard_checks(work, args.pilots, args.stim)
        if args.columns:
            folder = BASE / "encoded" / "Extensions"
            for C, reads, name in [(22, 9, "c22_nine.json"), (32, 1, "c32_single.json")]:
                run(
                    folder / "column_replay.py",
                    "--cap",
                    C,
                    "--copies",
                    reads,
                    "--save",
                    work / name,
                )
                observed = json.loads((work / name).read_text(encoding="utf8"))
                assert observed == json.loads((folder / name).read_text(encoding="utf8"))
                print(name, "encoded replay matched", observed["released"])
        if args.controls:
            run(model / "test_shuffled.py")
            for n, v in (
                (1024, "1"),
                (1024, "19/20"),
                (2048, "1"),
                (2048, "19/20"),
                (4096, "19/20"),
            ):
                run(
                    model / "shuffled_bell.py",
                    "--n",
                    n,
                    "--visibility",
                    v,
                    "--output",
                    work / "shuffle",
                )
            check_control(model / "results", work / "shuffle")
        if args.herald:
            run(
                herald / "herald_alignment.py",
                "--data",
                args.herald.resolve(),
                "--output",
                work / "herald",
            )
            check_control(herald / "results", work / "herald")
        if args.faults:
            run(
                BASE / "code" / "gate_faults.py",
                "--runs",
                8192,
                "--workers",
                args.workers,
                "--out",
                work / "faults.csv",
            )
            compare_file(BASE / "data" / "gate_faults.csv", work / "faults.csv")
    if args.figures:
        from make_figures import make

        make()
        run(BASE / "extras" / "selection" / "figures.py")
    print("Checks passed.")


if __name__ == "__main__":
    main()
