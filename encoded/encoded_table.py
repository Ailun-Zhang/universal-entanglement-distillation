"""Caps and exact integer transfer for logically encoded receiver variants."""

import csv
import sys
from fractions import Fraction as F
from functools import lru_cache
from math import comb
from pathlib import Path

BASE = Path(__file__).resolve().parent


def locate():
    options = [BASE, BASE.parent / "confirmed"]
    return next(x for x in options if (x / "blind_buffer.py").exists())


CODE = locate()
sys.path.insert(0, str(CODE))
from blind_buffer import CAPS, D, N, Q, packets, size
from golay_soft import LOCAL, NWORDS, failure
from hard_buffer_bounds import close_law, decimal, gate_bound, open_law, read_pilot

BUDGET = {20: 333, 22: 396, 32: 500}
GRID = 1 << 84
EPS = F(1, N * N)


def convolution(x, y):
    z = [0] * (len(x) + len(y) - 1)
    for i, u in enumerate(x):
        for j, v in enumerate(y):
            z[i + j] += u * v
    return z


def rawbin(n):
    return [comb(n, i) * 3**i for i in range(n + 1)]


@lru_cache(None)
def support(m):
    poly = [1]
    for n in range(m - Q + 1, m + 1):
        w = rawbin(n)
        w[0] = 0
        poly = convolution(poly, w)
    return poly


@lru_cache(None)
def gate_survival(m, r, allowed):
    if gate_bound(m, r, False) <= allowed:
        return F(1)
    k = m - Q
    v = Q * (2 * m - Q - 1) // 2 + r * (2 * k - r - 1) // 2
    z = convolution(support(m), rawbin(v))
    assert len(z) - 1 == gate_bound(m, r, False)
    assert F(sum(i * x for i, x in enumerate(z)), sum(z)) <= gate_bound(m, r, True)
    return F(sum(z[: allowed + 1]), sum(z))


def output_counts(c, d, gates):
    x = [0] * (c - Q)
    for m, k in open_law(c, d).items():
        for r, l in close_law(d).items():
            if m - Q - r <= 0:
                continue
            keep = gate_survival(m, r, gates)
            x[m - Q - r] += k * l * int(GRID * keep)
    total = GRID * 50 ** size(c, d)
    x[0] = total - sum(x)
    assert x[0] >= 0
    z = [1]
    for _ in range(packets(c)):
        z = convolution(z, x)
    assert sum(z) == total ** packets(c)
    return z, sum(z)


def trial(c, pilots, gates=None, rate=LOCAL, copies=9):
    if gates is None:
        gates = BUDGET[c]
    j = packets(c)
    theta, score, unit, cost = failure(gates, c, j, rate, copies)
    ideal = j * F(4 ** (c - 1 - Q) - 1, 4 ** (c - 1) - 1)
    risk = ideal + cost
    assert risk < EPS
    vals = []
    for d in range(1, D + 1):
        ok = 1 - pilots[c, d]
        v, b = output_counts(c, d, gates)
        rem = F(99, 100) + risk
        a = 0
        k = 0
        for y in range(len(v) - 1, 0, -1):
            a += v[y]
            if ok * a >= b * rem:
                k = y
                break
        vals.append((d, k, v, b, ok))
    goal = min(x[1] for x in vals)
    confidence = min(ok * F(sum(v[goal:]), b) - risk for d, k, v, b, ok in vals)
    assert confidence >= F(99, 100)
    return [
        c,
        c * NWORDS,
        gates,
        decimal(theta, True),
        decimal(score, True),
        decimal(unit, True, 23),
        decimal(cost, True, 23),
        decimal(ideal, True, 23),
        decimal(risk, True, 23),
        goal,
        decimal(confidence),
    ]


if __name__ == "__main__":
    import argparse

    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--data", type=Path, default=CODE, help="folder with deadline_errors.csv")
    cli.add_argument("--out", type=Path, default=BASE / "encoded.csv")
    opt = cli.parse_args()
    pilots = read_pilot(opt.data / "deadline_errors.csv")
    table = [trial(cap, pilots) for cap in CAPS]
    for row in table:
        print(*row)
    with opt.out.open("w", encoding="utf8", newline="") as f:
        writer = csv.writer(f, lineterminator="\n")
        writer.writerow(
            "C physical_per_side gate_cut theta_upper Z_upper "
            "decoder_bit_upper physical_penalty_upper ideal_risk_upper "
            "total_risk_upper uniform_yield joint_lower".split()
        )
        writer.writerows(table)
