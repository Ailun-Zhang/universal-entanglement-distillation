"""Paired synthetic examples for the two finite sources.

Each of the four controllers sees the same input labels and initial pilot
in a matched run. The policy and instrument seeds are separate. The six
consecutive seeds were fixed before generating the table. These traces
are illustrations. The decision and probability bounds use no samples.
"""

import argparse
import csv
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

from receiver import simulate

BASE = Path(__file__).resolve().parents[1]
SEEDS = range(2503, 2509)
MODES = ("base", "uniform", "filter", "pilot")


def pair(settings):
    law, seed = settings
    policy = 190 + seed - 2503
    rows = []
    starts = []
    for mode in MODES:
        r = simulate(
            32768, source=law, seed=seed, policy=policy, controller=mode, readout=0.01, copies=9
        )
        frames = r["frames"]

        def subtotal(rule):
            return sum(f["reported"] for f in frames if f["rule"] == rule)

        def count(rule):
            return sum(f["rule"] == rule for f in frames)

        starts.append((r["estimated_lag"], frames[0]["reported"], frames[0]["rule"]))
        assert sum(subtotal(j) for j in ("direct", "lag", "script0")) == r["total"]
        rows.append(
            [
                law,
                seed,
                policy,
                mode,
                r["estimated_lag"],
                count("direct"),
                count("lag"),
                count("script0"),
                subtotal("direct"),
                subtotal("lag"),
                subtotal("script0"),
                r["total"],
                r["incorrect"],
            ]
        )
    assert len(set(starts)) == 1
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workers", type=int, default=2)
    parser.add_argument("--out", type=Path, default=BASE / "data/paired_runs.csv")
    a = parser.parse_args()
    jobs = [(law, seed) for law in ("bit", "delay") for seed in SEEDS]
    with (
        ProcessPoolExecutor(max_workers=a.workers) as pool,
        a.out.open("w", encoding="utf8", newline="") as f,
    ):
        out = csv.writer(f, lineterminator="\n")
        out.writerow(
            "source input_seed policy_seed controller pilot_lag direct_frames lag_frames script_frames direct_pairs lag_pairs script_pairs total bad".split()
        )
        for result in pool.map(pair, jobs):
            out.writerows(result)
            print(result[0][:2], [(r[3], r[-2], r[-1]) for r in result], flush=True)


if __name__ == "__main__":
    main()
