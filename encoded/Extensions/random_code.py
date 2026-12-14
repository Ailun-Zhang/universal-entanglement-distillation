"""Smaller existence comparison; its decoding need not be efficient."""

import sys
from fractions import Fraction as F
from math import comb
from pathlib import Path

BASE = Path(__file__).resolve().parent
sys.path.insert(0, str(BASE.parent))
from encoded_table import BUDGET, EPS, N, Q, packets
from golay_soft import channel, round_up


def random_bound(n, p):
    assert n % 2 == 1 and 0 < p < F(1, 2)
    a, b = p.as_integer_ratio()
    k = (1 << (n // 2)) + 1
    num = vol = 0
    prob = (b - a) ** n
    for i in range(n + 1):
        mult = comb(n, i)
        vol += mult
        if 2 * i >= n:
            weight = k
        else:
            weight = min(k, vol - 1)
        num += mult * prob * weight
        prob = prob * a // (b - a)
    return F(num, k * b**n)


def screen(c, r, n):
    rate = round_up(channel(BUDGET[c], copies=r))
    err = random_bound(n, rate)
    cost = 4 * N * err
    ideal = packets(c) * F(4 ** (c - 1 - Q) - 1, 4 ** (c - 1) - 1)
    return [c, r, n, c * n, float(err), float(ideal + cost), ideal + cost < EPS]


if __name__ == "__main__":
    for c in [20, 22, 32]:
        for r in [9, 1]:
            lo, hi = 24, 350
            while hi - lo > 1:
                mid = (lo + hi) // 2
                if screen(c, r, 2 * mid + 1)[-1]:
                    hi = mid
                else:
                    lo = mid
            print(screen(c, r, 2 * hi + 1))
