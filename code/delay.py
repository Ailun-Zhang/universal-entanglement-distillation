"""Fixed-length benchmarks for an unknown delayed binary phase source.

All comparisons of probabilities and thresholds are between integers, even for
a fractional last likelihood shell. No normal approximation is used for data.
"""

from fractions import Fraction
from math import comb, log2


def rate(p):
    """Asymptotic known-source rate (bits or pairs/site)."""
    return 1.0 + p * log2(p) + (1.0 - p) * log2(1.0 - p)


def floorlog(a):
    """Floor log base two of a positive integer or rational."""
    if a <= 0:
        raise ValueError("logarithm requires a positive argument")
    x, y = a.numerator, a.denominator
    d = x.bit_length() - y.bit_length()
    return d - int((x << max(0, -d)) < (y << max(0, d)))


def rank(m, p, alpha):
    """Smallest fractional number of innovation strings carrying mass alpha."""
    if not (m > 0 and 0 < p < Fraction(1, 2) and 0 < alpha <= 1):
        raise ValueError("need m > 0, 0 < p < 1/2, 0 < alpha <= 1")
    a, b = p.as_integer_ratio()
    u, v = alpha.as_integer_ratio()
    target = u * b**m
    # 'each' includes v, to make every mass comparison an integer comparison.
    each = v * (b - a) ** m
    before, volume, mult = 0, 0, 1
    for w in range(m + 1):
        whole = mult * each
        if before + whole >= target:
            return w, Fraction(volume * each + target - before, each)
        volume += mult
        before += whole
        mult = mult * (m - w) // (w + 1)
        each = each * a // (b - a)
    raise ArithmeticError("invalid mass")


def compare(n, lag=8, p=Fraction(1, 50), alpha=Fraction(99, 100)):
    m = n - lag
    eps = Fraction(1, n * n)
    wc, sc = rank(m, p, alpha)
    if alpha > 1 - eps:
        raise ValueError("no nontrivial guarantee at this target")
    wt, st = rank(m, p, alpha / (1 - eps))
    likelihood = eps * (1 << m)
    kplus = max(0, floorlog(1 + likelihood / sc))
    kminus = max(0, floorlog(likelihood / st))
    type_bound = max(
        0, floorlog(likelihood / (lag * (lag + 1) * (m + 1) * comb(m, min(wt, m // 2))))
    )
    # Uniform allocation over integer lengths, telescoping the nested lists.
    # For k = 1,...,n we use prefix size 2 eps 2^(n-k) / ((n+1) lag (lag+1)).
    ranked = max(0, floorlog(2 * likelihood / (st * (n + 1) * lag * (lag + 1))))
    return n, m, wc, wt, ranked, kplus, kplus - ranked, kminus, type_bound
