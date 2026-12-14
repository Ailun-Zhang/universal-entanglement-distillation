"""Exact certificates for the minimax loss in the fixed-delay example.

For every p in [a,b], not just the endpoints, the ratio S_p(alpha)/S_p(tau)
is at least the constant c certified below. Fractions are never replaced by
floating point numbers when deciding inequalities. See the supplement.
"""

from fractions import Fraction as F
from math import comb, isqrt

from delay import floorlog, rank


def corner_c(m, a, b, alpha, tau, parts):
    """Rectangular lower bounds on the mass at the tau quantile."""

    def pmf(w, p):
        return comb(m, w) * (1 - p) ** (m - w) * p**w

    p0, t0 = a, rank(m, a, tau)[0]
    c = alpha / tau
    for i in range(1, parts + 1):
        p1 = a + (b - a) * i / parts
        t1 = rank(m, p1, tau)[0]
        if t1:
            lo = max(1, t0)
            # Binomial mass is unimodal separately in p and in w. Its
            # minimum on the containing rectangle is at one of four corners.
            h = min(pmf(w, p) for w in (lo, t1) for p in (p0, p1))
            c = min(c, 1 - (tau - alpha) * (m - lo + 1) / (lo * h))
        p0, t0 = p1, t1
    return max(c, F(0))


def mode_c(m, a, b, alpha, tau):
    """Uniform bound from the binomial mode and monotone ratios."""
    var12 = 1 + 12 * m * b * (1 - b)
    ceilroot = 1 + isqrt((var12.numerator - 1) // var12.denominator)
    w0 = max(1, rank(m, a, tau)[0])
    h = min(tau, 1 - tau) / ceilroot
    return max(F(0), min(alpha / tau, 1 - (tau - alpha) * (m - w0 + 1) / (w0 * h)))


def ceil_log(x):
    return -floorlog(F(1, 1) / x)


def certificate(n, lag=8, a=F(1, 50), b=F(1, 5), alpha=F(99, 100)):
    """Return the two integer bounds for the figure, n=256,...,16384."""
    m = n - lag
    eps = F(1, n * n)
    tau = alpha / (1 - eps)
    if not (m > 0 and 0 < a < b < F(1, 2) and tau < 1):
        raise ValueError("invalid lag, interval or success target")
    first, last = rank(m, b, tau)[1], rank(m, a, tau)[1]
    multiplier = eps * (1 << m)
    # Every integer in [v0, v1] is attained by f(p) at some design p.
    v0 = ceil_log(multiplier / first)
    v1 = floorlog(multiplier / last)
    # Every possible informed optimum K* is in [k0,k1].
    k0 = floorlog(multiplier / first)
    k1 = floorlog(1 + multiplier / rank(m, a, alpha)[1])
    if k0 <= 0 or v0 > v1:
        raise ValueError("bounds here are for positive thresholds")
    method = "mode"
    c = mode_c(m, a, b, alpha, tau)
    if c < F(23, 25):
        method = "128 intervals"
        c = max(c, corner_c(m, a, b, alpha, tau, 128))
    if c < F(23, 25):
        raise ValueError("refine the partition for this parameter range")
    # Use the SAME conservative constant for all sizes.
    c0 = F(23, 25)
    demand = c0 * (v1 - v0 + 1) / 2
    cost = F(k1 - k0 + 2, 2) / (c0 * (1 - F(1, 1 << k0)))
    lower = min(v0, ceil_log(demand))
    upper = min(k1, ceil_log(cost))
    assert 0 <= lower <= upper <= k1
    return (
        n,
        m,
        method,
        (10**8 * c).__floor__(),
        v0,
        v1,
        k0,
        k1,
        lower,
        upper,
        f"{float(demand):.8f}",
        f"{float(cost):.8f}",
    )


def table():
    return [certificate(2**i) for i in range(8, 15)]


if __name__ == "__main__":
    for result in table():
        print(*result)
