"""Exact release and joint-success laws of one complete identity-script frame.

The script uses only integer and Fraction arithmetic. States of the retained
register are reduced to a zero/nonzero indicator. Uniform latent mixture bits
are shared between adjacent packets at the two split groups in each triplet.
"""

from fractions import Fraction as F
from math import comb
from functools import lru_cache
from itertools import product
from script_arm import IDEAL, EMIT, QG, NU, outward, one_frame

K = 4**QG
D = F(1, K - 1)
B = F(1, 4)
T = F(K - 4, 4 * (K - 1))
R = (1 - NU) ** (2 * QG)
C = B / (1 - NU) ** 2


def mul(p, q):
    z = [F(0)] * (len(p) + len(q) - 1)
    for j, x in enumerate(p):
        for k, y in enumerate(q):
            z[j + k] += x * y
    return z


def packet(i, left, right):
    # Mixture bits left,right for emitted groups 7 and 14.
    # A bit of one selects the uniform component of that group.
    regions = []
    for g in range(20):
        counts = []
        for a, b in [(0, 21), (21, 39), (39, 60)]:
            counts.append(max(0, min(9 * g + 9, 60 * i + b) - max(9 * g, 60 * i + a)))
        if any(counts):
            regions.append((g, *counts))
    assert [sum(row[j] for row in regions) for j in range(1, 4)] == [21, 18, 21]

    @lru_cache(None)
    def moment(x, y, z):
        # Expected x^a y^b z^c for the three uniform-position counts.
        value = F(1)
        for g, r, s, t in regions:
            piece = x**r * y**s * z**t
            if g in (6, 13):
                value *= piece if (left if g == 6 else right) else 1
            else:
                value *= IDEAL + (1 - IDEAL) * piece
        return value

    hit = F(1, K) + (1 + D) * R * (moment(B, T, C) - moment(1, T, C) / K)
    hit -= D * (moment(B, T, 1) - moment(1, T, 1) / K)
    v = B / T
    good = R * moment(B, B, C) + D * T**18 * (
        moment(1, v, 1) - moment(B, v, 1) - R * (moment(1, v, C) - moment(B, v, C))
    )
    assert 0 <= good <= hit <= 1
    return hit, good


def exact():
    triples = [[[F(0)] * (k + 1) for k in range(4)] for _ in range(2)]
    for a, b in product((0, 1), repeat=2):
        w = IDEAL ** (2 - a - b) * (1 - IDEAL) ** (a + b)
        polys = [[w], [w]]
        for i in range(4):
            for law in (0, 1):
                for j, x in enumerate(polys[law]):
                    triples[law][i][j] += x
            if i < 3:
                p, g = packet(i, a, b)
                polys[0] = mul(polys[0], [1 - p, p])
                polys[1] = mul(polys[1], [1 - p, g])
    actual = []
    counts = [F(0)] * 10
    for i in range(65):
        counts[3 * i // 20] += comb(64, i) * EMIT**i * (1 - EMIT) ** (64 - i)
    for law in (0, 1):
        acc = [F(0)] * 10
        full = [F(1)]
        for k, mass in enumerate(counts):
            if k > 0 and k % 3 == 0:
                full = mul(full, triples[law][3])
            poly = mul(full, triples[law][k % 3])
            for j, value in enumerate(poly):
                acc[j] += value * mass
        actual.append(acc)
    raw, good = actual
    assert sum(raw) == 1 and raw[0] == good[0]
    assert all(0 <= x <= y for x, y in zip(good, raw))
    debt = 1 - sum(good)
    assert 0 <= debt <= 9 * D
    credited, den = one_frame(False)
    for j in range(1, 10):
        assert 0 <= sum(raw[j:]) - F(sum(credited[j:]), den) <= 9 * D
    return raw, good


if __name__ == "__main__":
    from argparse import ArgumentParser
    from pathlib import Path
    import csv

    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path)
    args = parser.parse_args()
    raw, good = exact()
    print("Exact one-frame joint error bounded above by", outward(1 - sum(good), "upper", 32))
    if args.out:
        args.out.mkdir(parents=True, exist_ok=True)
        with (args.out / "exact_frame.csv").open("w", encoding="utf8", newline="") as f:
            w = csv.writer(f, lineterminator="\n")
            w.writerow(["packets", "raw_lower", "raw_upper", "joint_lower", "joint_upper"])
            for k, (a, b) in enumerate(zip(raw, good)):
                w.writerow(
                    [k, *[outward(x, v, 56) for x in (a, b) for v in ["lower", "upper"]]]
                )
