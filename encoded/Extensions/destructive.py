"""Optional physical single-readout certificate using a syndrome veto."""

import csv
import sys
from fractions import Fraction as F
from pathlib import Path

BASE = Path(__file__).resolve().parent
sys.path.insert(0, str(BASE.parent))
from encoded_table import (
    BUDGET,
    CODE,
    EPS,
    GRID,
    D,
    N,
    Q,
    close_law,
    convolution,
    decimal,
    gate_survival,
    open_law,
    packets,
    read_pilot,
    size,
)
from golay_soft import channel, round_up, soft_bound


def point(c, denominator):
    j, g = packets(c), BUDGET[c]
    alpha = F(1, denominator)
    b0 = soft_bound(round_up(F(1, 100)))[1]
    bm = soft_bound(round_up(channel(g, copies=1)))[1]
    bo = soft_bound(round_up(channel(g, copies=0)))[1]
    excess = 4 * j * (c - 1) * max(bo, alpha * bm) + 2 * N * b0
    ideal = j * F(4 ** (c - 1 - Q) - 1, 4 ** (c - 1) - 1)
    assert ideal + excess < EPS
    return ideal + excess, (alpha + 1 / alpha) * bm, bm, bo, b0


def test(c, pilots, denominator):
    j, g = packets(c), BUDGET[c]
    risk, veto, bm, bo, b0 = point(c, denominator)
    vals = []
    for d in range(1, D + 1):
        den = 50 ** size(c, d) * GRID
        x = [0] * (c - Q)
        for m, y in open_law(c, d).items():
            for r, l in close_law(d).items():
                if m - Q - r <= 0:
                    continue
                u = 1 - 2 * (2 * Q + r) * veto
                assert u > 0
                x[m - Q - r] += y * l * int(GRID * u * gate_survival(m, r, g))
        x[0] = den - sum(x)
        assert x[0] >= 0
        vals0 = [1]
        for _ in range(j):
            vals0 = convolution(vals0, x)
        assert sum(vals0) == den**j
        ok = 1 - pilots[c, d]
        s = 0
        for k in range(len(vals0) - 1, 0, -1):
            s += vals0[k]
            if ok * s >= (risk + F(99, 100)) * den**j:
                vals.append((d, k, ok, vals0, den**j))
                break
    assert len(vals) == D
    goal = min(k for d, k, *_ in vals)
    conf = min(ok * F(sum(v[goal:]), e) - risk for d, k, ok, v, e in vals)
    return [
        c,
        j,
        g,
        denominator,
        decimal(bm, True, 22),
        decimal(bo, True, 22),
        decimal(veto, True, 22),
        decimal(risk, True, 22),
        goal,
        decimal(conf),
    ]


if __name__ == "__main__":
    import argparse

    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--data", type=Path, default=CODE)
    cli.add_argument("--out", type=Path, default=BASE / "destructive.csv")
    opts = cli.parse_args()
    p = read_pilot(opts.data / "deadline_errors.csv")
    with opts.out.open("w", encoding="utf8", newline="") as f:
        writer = csv.writer(f, lineterminator="\n")
        writer.writerow(
            "cap packets gate_cut reciprocal_threshold read_B_upper output_B_upper "
            "per_measurement_veto_upper risk_upper uniform_yield joint_lower".split()
        )
        for c, t in [(20, 5000), (22, 50), (32, 500)]:
            row = test(c, p, t)
            print(*row)
            writer.writerow(row)
