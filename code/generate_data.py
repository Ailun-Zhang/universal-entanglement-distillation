"""Regenerate the numbers used for the figures and finite-length example."""

from __future__ import annotations

import csv
from pathlib import Path

import finite_menu
import single
import test_receiver
from delay import compare, rate
from experiment import emit_experiment
from feedback_example import run as feedback_rows
from minimax import table
from selection import selection_moments
from test_circuits import traces

BASE = Path(__file__).resolve().parents[1]
DATA = BASE / "data"


def write(name, columns, rows):
    DATA.mkdir(exist_ok=True)
    with (DATA / name).open("w", encoding="utf-8", newline="") as f:
        out = csv.writer(f, lineterminator="\n")
        out.writerow(columns.split())
        out.writerows(rows)


def correlations():
    """Two-site correlations of X_A X_B, for the two phase sources in Fig. 1."""
    for s in range(1, 33):
        for t in range(1, 33):
            diff = abs(s - t)
            delayed = 0.96 ** (diff // 8) if diff % 8 == 0 else 0.0
            yield s, t, int(s == t), f"{delayed:.6f}"


def penalties():
    # Integer lengths on a log mesh. Compute for fixed m, not random m.
    grid = sorted({round(2 ** (i / 12)) for i in range(12 * 11 + 1)})
    curves = {j: selection_moments(grid, j) for j in (2, 4, 8)}
    for m in grid:
        yield (m, *(f"{curves[j][m]:.10f}" for j in curves))


def finite():
    # The integer steps of the finite-size bounds are resolved by this grid.
    # All plotted symbols are members of this table.
    for n in sorted({round(2 ** (i / 16)) for i in range(16 * 4, 16 * 14 + 1)}):
        yield compare(n)


def main():
    write("correlations.csv", "s t independent delayed", correlations())
    emit_experiment(write)
    import ablation
    single.tables(write)
    write("menu.csv", finite_menu.HEADER, finite_menu.table())
    write("trajectories.csv", test_receiver.HEADER, test_receiver.traces())
    ablation.tables(write, DATA)
    write("selection.csv", "m J2 J4 J8", penalties())
    write(
        "feedback.csv",
        "frame prob_code2 chosen released next_prob_code2 terminal_checks bad",
        feedback_rows(),
    )
    write(
        "circuit_traces.csv",
        "design seed estimated_lag released bad measured_pairs local_readout_bits local_entanglers",
        traces(),
    )
    rows = list(finite())
    write(
        "lengths.csv",
        "N innovations converse_w achievable_w achievable upper gap known_achievable type_bound",
        rows,
    )
    write(
        "minimax.csv",
        "N innovations method c_low_times_1e8 v0 v1 k0 k1 lower upper demand cost",
        table(),
    )
    print("Lag 8, p = 1/50, target 99/100, all-input risk N^(-2)")
    print("N      achievable    upper     gap")
    for n, _, _, _, a, b, gap, _, _ in rows:
        if n & (n - 1) == 0:
            print(f"{n:5d} {a:11d} {b:8d} {gap:7d}")
    print(f"Asymptotic rate: {rate(0.02):.12f}")


if __name__ == "__main__":
    main()
