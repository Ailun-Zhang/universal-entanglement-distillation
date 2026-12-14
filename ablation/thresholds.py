"""Short proof of the 99% thresholds in the Supplemental Material.

Only standard-library rational arithmetic. This argument uses a single
coupling to ideal reads. The independent program in group/ keeps the
read errors inside the distribution and gives sharper bounds.
"""

from fractions import Fraction as F
from math import comb


def tail(n, r, p):
    return sum(comb(n, k) * p**k * (1 - p) ** (n - k) for k in range(r, n + 1))


def checks():
    s = F(173, 200)
    z = s**16
    a = z + (1 - z) * F(2**25 - 1, 2**32 - 1)
    t7, t14 = (tail(64, k, a) for k in (7, 14))
    delta = 2 * 32768 * tail(9, 5, F(1, 100))
    d = s**60 + F(1, 4**20 - 1)
    # One initial packet spans six full groups and six places of a seventh.
    # A spurious emitting group with six specified clean pairs imposes
    # 7+12 binary constraints on the scrambled nonzero Pauli label.
    one = t7 * (z / a) ** 7 - t14
    any_release = t7 * ((z + F(1, 2**19)) / a) ** 7 + F(1, 4**21 - 1) + t14
    assert one > F(312, 1000) and any_release < F(325, 1000)
    assert max(t14, 8 * d) < F(61, 10000)

    # Upward rounding after the only positive reward (18) on an otherwise
    # empty history. The next zero reaches a fixed point.
    scale = 64**3

    def ceil(x):
        return -(-x.numerator // x.denominator)

    def transition(x, y, release):
        p = F(1, 6) + F(2 * y, 3 * (x + y))
        eta = F(1, 12 * 6)
        return ceil(F(scale * x, x + y)), ceil(
            F(scale * y, x + y) * (1 + eta * release / (1024 * p))
        )

    w = transition(1, 1, 18)
    h = transition(*w, 0)
    assert w == (131072, 131136) and h == (131041, 131104) and transition(*h, 0) == h
    for x, y in (w, h):
        assert F(1, 6) + F(2 * max(x, y), 3 * (x + y)) < F(501, 1000)
    no_others = 1 - F(501, 1000) * (F(325, 1000) + 8 * d)
    upper19 = 1 - (1 - 14 * d) * F(31, 2) * F(312, 1000) * no_others**30 + delta
    assert upper19 < F(98, 100)

    # Independent upper envelope on the remaining frames, Y capped at 73.
    p0, p18, p73 = F(675, 1000), F(3189, 10000), F(61, 10000)
    assert p0 + p18 + p73 == 1
    short = sum(comb(31, i) * p18**i * p0 ** (31 - i) for i in range(5))
    upper73 = 1 - (1 - 14 * d) * short + delta
    assert upper73 < F(99, 100)
    # Decimal endpoints rounded out for display only.
    for key, p in (
        ("report >=19, weighted or fair", upper19),
        ("report >=73, any later schedule", upper73),
    ):
        v = ceil(p * 10**12)
        print(f"{key} <= {v // 10**12}.{v % 10**12:012d}")


if __name__ == "__main__":
    checks()
