"""Finite rate certificates for the same switching receiver at many horizons.

Every convolution is on a nonnegative lattice. Entries are floored at each
step. All displayed lower bounds are rounded down. The controller has no
access to the calibration error, input law, or proof distributions here.
"""

from fractions import Fraction as F
from functools import lru_cache
from math import comb

from certificates import rounded, tail
from delivery import Design
from online import opportunity
from pilots import pilot_bound
from receiver import Plan
from rolling import PREFIX as PILOT
from rolling import layout

P = F(1, 50)
D = 8
SCALE = 1 << 76
SIZES = (1000, 1024, 2048, 4096, 8192, 10000, 16384, 32768, 65536, 100000)


def floor_scaled(x):
    return int(x * SCALE)


def fold(a, b):
    v = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                v[i + j] += x * y
    return [q // SCALE for q in v]


def mix(first, other, m, fraction):
    if m == 1:
        return list(first)
    b = [floor_scaled(F(x, SCALE) * fraction) for x in other]
    b[0] += floor_scaled(1 - fraction)
    n = m - 1
    out = list(first)
    while n:
        if n & 1:
            out = fold(out, b)
        n >>= 1
        if n:
            b = fold(b, b)
    assert sum(out) <= SCALE
    return out


@lru_cache(None)
def pilot_charge(d=D, p=P):
    loss = pilot_bound(d, 1024, Design(1, PILOT, (), common=True), p=p)
    flat = F(2, 2**d) * (1 - p) ** (PILOT - d)
    return min(1, loss + flat)


def gate_cap(q, L):
    w = F(3 * q * 4**q * (L - 2 * q), 2 * (4**q - 1)) + q**2 + q
    return -(-w.numerator // w.denominator)


@lru_cache(None)
def count_law(targets, L, q, flag, p=P):
    """Count packets whose inputs are all clean and gates all survive.
    Separate the binomial number of accepted targets from conditional
    cleanliness. An upper bound on the mean gate count suffices by Jensen.
    """
    a = (1 - p) ** 2 + p**2
    u = ((1 - p) ** 2 / a) ** L * (1 - flag) ** (2 * gate_cap(q, L))
    # Replacing the Bernoulli success parameter by a smaller dyadic makes
    # every upper tail smaller under the same uniform random variates.
    u = F(floor_scaled(u), SCALE)
    num, den = a.as_integer_ratio()
    npackets = targets // L
    grouped = [0] * (1 + npackets)
    for k in range(targets + 1):
        grouped[k // L] += comb(targets, k) * num**k * (den - num) ** (targets - k)
    denom = den**targets
    assert sum(grouped) == denom
    prob = [F(0)] * (npackets + 1)
    for m, w in enumerate(grouped):
        for j in range(m + 1):
            prob[j] += F(w, denom) * comb(m, j) * u**j * (1 - u) ** (m - j)
    assert sum(prob) == 1
    return tuple(map(floor_scaled, prob))


def row(n, flag=F(0), goal=F(99, 100)):
    plan = Plan.make(n)
    c = plan.clock
    sizes = [layout(c.B, D, prefix=x) for x in (PILOT, 0)]
    first, other = [count_law(cycles * lanes, plan.L, plan.qf, flag) for cycles, lanes in sizes]
    assert len(first) - 1 <= plan.fast_cap and len(other) - 1 <= plan.fast_cap
    vote = 2 * n * tail(9, 4, F(1, 100))
    eps = F(1, n**plan.beta)
    units = plan.L - 2 * plan.qf
    assert plan.risk <= eps and len(first) - 1 < plan.fast_cap

    def G(k):
        base = opportunity(c, k * units)
        dist = mix(first, other, c.m, base)
        prob = F(sum(dist[k:]), SCALE)
        return base, (1 - pilot_charge()) * prob - vote - eps

    left, right = 0, len(first) + (c.m - 1) * (len(other) - 1)
    while right - left > 1:
        mid = (left + right) // 2
        if G(mid)[1] >= goal:
            left = mid
        else:
            right = mid
    hits = left
    base, g = G(hits)
    assert hits > 0 and g >= goal and G(hits + 1)[1] < goal
    return (
        c.N,
        c.m,
        c.B,
        plan.L,
        plan.qf,
        plan.qg,
        c.J,
        str(flag),
        plan.threshold * c.m if not flag else "",
        units,
        hits,
        units * hits,
        rounded(base, False, 10) if c.m > 1 else "",
        rounded(pilot_charge(), True, 12),
        rounded(vote, True, 12),
        rounded(plan.risk, True, 15),
        rounded(g, False, 12),
    )


HEADER = "N frames sites packet q_fast q_script menu herald clean_target step good_packets target even_probability pilot_upper readout_upper risk_upper G_lower"


def table():
    for n in SIZES:
        for flag in (F(), F(1, 10000)):
            yield row(n, flag)


if __name__ == "__main__":
    print(HEADER)
    for line in table():
        print(*line, flush=True)
