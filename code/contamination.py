"""Finite bounds for delayed phase noise under input contamination.

The nominal source has 1024 qubit pairs, delay 8, and flip probability 1/50.
Require H((1-lambda)rho + lambda sigma) <= 1/N**2 for every input sigma.
The target is joint nominal success >= 99/100. No simulation or numerical
optimization is used. All decisions are integer or Fraction comparisons.
CSV lower success bounds are rounded down, risk bounds up.
"""

from fractions import Fraction as F
from math import comb


def floor_log2(z):
    """Integer part rounded toward minus infinity, exact for z > 0."""
    a, b = z.numerator, z.denominator
    assert a > 0 and b > 0
    k = a.bit_length() - b.bit_length()
    return k - int((a << max(0, -k)) < (b << max(0, k)))


def display(z, digits=16, up=False):
    """Fixed decimal with specified outward rounding."""
    assert z >= 0
    unit = 10**digits
    q, r = divmod(z.numerator * unit, z.denominator)
    q += int(up and r != 0)
    return f"{q // unit}.{q % unit:0{digits}d}"


def risk_rows():
    n, lag, a, b = 1024, 8, 1, 50
    m = n - lag
    target, eps = F(99, 100), F(1, n * n)
    den = b**m
    cutoff = 31
    count = [comb(m, w) for w in range(cutoff + 3)]
    one = [a**w * (b - a) ** (m - w) for w in range(cutoff + 3)]
    vol = [sum(count[: w + 1]) for w in range(cutoff + 3)]
    mass = [c * q for c, q in zip(count, one)]
    cdf = [sum(mass[: w + 1]) for w in range(cutoff + 3)]
    assert cdf[cutoff - 1] < target * den <= cdf[cutoff]
    # Minimum uniform mass of a test with nominal mean at least target.
    rank = vol[cutoff - 1] + (target * den - cdf[cutoff - 1]) / one[cutoff]
    v = rank / (1 << m)
    assert floor_log2(1 + eps / v) == 799
    assert floor_log2(1 / v) == 819

    def line(name, lam, s, success, nominal, worst):
        risk = (1 - lam) * nominal + lam * worst
        kel = m - s
        # Fair signs are separable. Hence G_r(U) <= min(2^-r,
        # eps/(lambda*(2^r-1))) if the risk constraint holds.
        upper = floor_log2(1 / v)
        if lam:
            upper = min(upper, floor_log2(1 + eps / (lam * v)))
        assert success >= target and risk <= eps and kel <= upper
        if lam:
            assert kel == upper
        return (
            name,
            str(lam),
            s,
            kel,
            upper,
            display(success),
            display(nominal, up=True),
            display(worst, up=True),
            display(risk, up=True),
            display(eps, up=True),
        )

    # Earliest match among the strings of weight at most 31.
    # A same-shell tie is conservatively counted as a possible error.
    s = 211
    cost = sum(mass[w] * vol[w] for w in range(cutoff + 1))
    success = F(cdf[cutoff], den) - F(cost, den << s)
    nominal = F(cost + (den - cdf[cutoff]) * vol[cutoff], den << s)
    yield line("first_match", F(0), s, success, nominal, F(vol[cutoff], 1 << s))

    def veto(lam, s, gap):
        # Report a word of weight w<=31 only when it matches and no other
        # word of weight <=w+gap matches. Otherwise report zero.
        lost = sum(mass[w] * (vol[w + gap] - 1) for w in range(cutoff + 1))
        false = sum(count[w] * (den - cdf[w + gap]) for w in range(cutoff + 1))
        success = F(cdf[cutoff], den) - F(lost, den << s)
        nominal = F(false, den << s)
        return line(f"veto_{gap}", lam, s, success, nominal, F(vol[cutoff], 1 << s))

    # Pointwise reliability only. This is a lower bound, not an optimum.
    yield veto(F(0), 209, 1)
    # Exact optima at eight distinct contamination levels.
    for j in range(8):
        answer = veto(F(1, 1 << j), 217 - j, 2)
        assert answer[3] == answer[4] == 799 + j
        yield answer


if __name__ == "__main__":
    import csv
    import sys

    out = csv.writer(sys.stdout, lineterminator="\n")
    out.writerow(
        "decoder lambda checks achieved upper G_lower "
        "H_nominal_upper H_all_upper H_mixed_upper epsilon".split()
    )
    out.writerows(risk_rows())
