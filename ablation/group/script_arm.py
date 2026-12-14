"""Independent rational audit of the N=32768 bit-flip example.

Only Python's standard library is needed. Run with python -B script_arm.py.
All decisions compare exact integers or Fractions. The one-frame credited
laws use exact inclusion-exclusion over all 512 subsets of the nine packets.
"""

from fractions import Fraction as F
from math import comb, lcm, prod
from collections import Counter
from functools import lru_cache

N = 32768
B = 1024
M = 32
PILOT = 176
L = 60
QF = 20
QG = 21
R = 31
S = F(173, 200)
P = 1 - S
E = F(sum(comb(9, i) * 99 ** (9 - i) for i in range(5, 10)), 100**9)
NU = 2 * E * (1 - E)
DIREC = 14
FILTER = 8
PACKETS = 9
FAST_FALSE = F(1, 4**QF - 1)
SCRIPT_FALSE = F(1, 4**QG - 1)
RISK = M * max(DIREC * FAST_FALSE, 34 * SCRIPT_FALSE)
assert RISK <= F(1, N * N)
# Joint probability of emission and each component of the output mixture.
U = S**16
A = (1 - NU) ** 7
A0 = A * (U - (1 - U) / (2**32 - 1))
A1 = (1 - U) * F(2**25, 2**32 - 1)
EMIT = A0 + A1
IDEAL = A0 / EMIT
assert 0 < A0 < EMIT < 1


def tail(n, k, p):
    a, b = p.as_integer_ratio()
    return F(sum(comb(n, i) * a**i * (b - a) ** (n - i) for i in range(k, n + 1)), b**n)


def marked(h):
    """Probability of emission with specified h of the nine labels ideal."""
    return A0 + A1 / 4**h


def first():
    return tail(64, 7, EMIT) * (marked(9) / EMIT) ** 6 * (marked(6) / EMIT) * (1 - NU) ** 42


def pattern(mask):
    """For each touched nine-pair group count selected and closing slots."""
    body = Counter()
    closing = Counter()
    for i in range(PACKETS):
        if mask & (1 << i):
            for k in range(L):
                j = (L * i + k) // 9
                body[j] += 1
                closing[j] += int(k >= L - QG)
    return Counter((n, closing[g]) for g, n in body.items())


def one_frame(all_clean=False):
    """Returns integer counts and a common denominator.

    all_clean=True credits only all-zero inputs with all local comparison
    parities correct. Otherwise the closing positions may contain errors
    canceled by their noisy comparisons. Data and register must be ideal.
    """
    base = lcm(A0.denominator, A1.denominator)
    a0, a1 = int(base * A0), int(base * A1)
    a = a0 + a1
    x, y = (1 - NU).as_integer_ratio()
    z = 4**L * y ** (2 * QG)
    den = base**64 * z**PACKETS
    moments = [0] * (PACKETS + 1)

    @lru_cache(None)
    def subsets(t, g):
        # Need at least t emissions. The g touched groups replace g factors a.
        return sum(comb(64, j) * a ** (j - g) * (base - a) ** (64 - j) for j in range(t, 65))

    @lru_cache(None)
    def pair(n, c):
        # Denominator for this factor is 4**n * y**(2*c).
        return a0 * 4**n * x ** (2 * c) + a1 * (x if all_clean else y) ** (2 * c)

    @lru_cache(None)
    def joint(top, items):
        g = sum(howmany for (n, c), howmany in items)
        weights = prod(pair(n, c) ** howmany for (n, c), howmany in items)
        return subsets((L * top + 8) // 9, g) * weights

    numer = [0] * (PACKETS + 1)
    for mask in range(1 << PACKETS):
        j = mask.bit_count()
        k = mask.bit_length()
        items = tuple(sorted(pattern(mask).items()))
        assert sum(n * d for (n, c), d in items) == L * j
        assert sum(c * d for (n, c), d in items) == QG * j
        numer[j] += joint(k, items)
    for j in range(PACKETS + 1):
        moments[j] = numer[j] * z ** (PACKETS - j)
    law = [
        sum((-1) ** (j - i) * comb(j, i) * moments[j] for j in range(i, PACKETS + 1))
        for i in range(PACKETS + 1)
    ]
    assert moments[0] == den and min(law) >= 0 and sum(law) == den
    assert all(
        moments[j] == sum(comb(i, j) * law[i] for i in range(j, PACKETS + 1))
        for j in range(PACKETS + 1)
    )
    return law, den


def iid_bounds(law, frames, threshold):
    """Outward bounds by flooring only at the inter-frame convolution."""
    weights, den = law
    scale = 1 << 100
    v = [x * scale // den for x in weights]
    total = sum(v)
    # Discard coefficients at or above threshold. The kept low-order
    # coefficients remain exact for the subprobability convolution.
    a = [1] + [0] * (threshold - 1)
    for _ in range(frames):
        a = [
            sum(a[j - i] * v[i] for i in range(min(j, len(v) - 1) + 1))
            for j in range(threshold)
        ]
    return (F(total**frames - sum(a), scale**frames), F(scale**frames - sum(a), scale**frames))


def down(x, bits=112):
    scale = 1 << bits
    return F((x.numerator * scale) // x.denominator, scale)


def up(x, bits=112):
    return -down(-x, bits)


def envelope(law, frames, fast_count, threshold=73):
    """Conditional stochastic domination at every integer up to threshold.
    Distinct packet lengths 18 and 20 matter, e.g. at 19 and 73.
    Works even if the next arm is chosen adaptively from the past.
    """
    scale = 1 << 112
    weights, den = law
    single_fast = S**60 + FAST_FALSE
    fast = [tail(fast_count, j, single_fast) for j in range(5)]
    gen = [F(sum(weights[j:]), den) + PACKETS * SCRIPT_FALSE for j in range(6)]
    survival = [scale]
    for x in range(1, threshold + 1):
        v = max(gen[(x + 17) // 18], fast[(x + 19) // 20])
        survival.append(int(up(v) * scale))
    pmf = [survival[j] - survival[j + 1] for j in range(threshold)]
    assert min(pmf) >= 0
    poly = [1] + [0] * (threshold - 1)
    sparse = [(i, n) for i, n in enumerate(pmf) if n]
    for _ in range(frames):
        poly = [sum(c * poly[k - i] for i, c in sparse if i <= k) for k in range(threshold)]
    return 1 - F(sum(poly), scale**frames)


def scripted_prob_after_one():
    """Exact rounded and unrounded weights after one 18-pair script result.

    Every other preceding report was zero. The selected script had
    probability 1/2, so x=(18/1024)/(1/2), Au=12*6=72.
    """
    scale = (M * 2) ** 3
    first = F(1, 2) * (1 + F(36, B * 72))
    pair = (scale // 2, int(first * scale))
    assert pair == (131072, 131136)

    def arm(pair):
        return F(1, 6) + F(2, 3) * F(pair[1], sum(pair))

    p1 = arm(pair)
    second = tuple(-(-z * scale // sum(pair)) for z in pair)
    assert second == (131041, 131104)
    assert tuple(-(-z * scale // sum(second)) for z in second) == second
    p2 = arm(second)
    assert max(p1, p2) < F(501, 1000)
    return p1, p2


def low_mass(direct, fast, script, one, p1, p2):
    """Probability of a zero report or just one script result of 18.
    For the zero history script probability is exactly one half. Between
    a single script hit and the next empty frame it is p1, thereafter p2.
    """

    def empty(w):
        return 1 - w * script - (1 - w) * fast

    e = empty(F(1, 2))
    rest = e**R
    for i in range(R):
        n = R - 1 - i
        rest += e**i * one / 2 * (1 if n == 0 else empty(p1) * empty(p2) ** (n - 1))
    return (1 - direct) * rest


def summary(law):
    v = first()
    risk_f = DIREC * FAST_FALSE
    risk_g = PACKETS * SCRIPT_FALSE
    single_fast = S**L + FAST_FALSE
    d_hi = up(1 - (1 - single_fast) ** DIREC)
    f_hi = up(1 - (1 - single_fast) ** FILTER)
    # The all-correct pilot selects direct on frame 1 and lag one later.
    # All 512 reference parities in a lag-one frame are correct on the
    # event used for f_lo. No assumption is made on other pilot histories.
    pilot = down((1 - NU) ** PILOT)
    fc = S**L * (1 - NU) ** (2 * QF)
    d_lo = down(1 - (1 - fc) ** DIREC)
    f_lo = down((1 - NU) ** 512 * (1 - (1 - fc) ** FILTER))
    weights, den = law
    a = 1 - F(weights[0], den)
    script_lo = down(a)
    script_hi = up(a + risk_g)
    one_lo = down(F(weights[1], den) - risk_g)
    one_hi = up(F(weights[1], den) + risk_g)
    p1, p2 = scripted_prob_after_one()
    # The milestone is the first positive result. Unknown pilot outcomes
    # can only worsen the conservative lower bound to the scripts alone.
    no_zero = (
        pilot * (1 - d_lo) * (1 - (f_lo + script_lo) / 2) ** R
        + (1 - pilot) * (1 - script_lo / 2) ** R
    )
    online18 = 1 - no_zero - RISK
    online18_hi = 1 - (1 - d_hi) * (1 - (f_hi + script_hi) / 2) ** R
    online19_hi = 1 - low_mass(d_hi, f_hi, script_hi, one_lo, p1, p2)
    online19_lo = (
        1
        - (
            pilot * low_mass(d_lo, f_lo, script_lo, one_hi, p1, p2)
            + (1 - pilot) * low_mass(0, 0, script_lo, one_hi, p1, p2)
        )
        - RISK
    )
    # A proof using only one packet and no inclusion-exclusion.
    next_packets = tail(64, 14, EMIT)
    simple_hi = up(v + next_packets + NU + SCRIPT_FALSE)
    simple_empty = 1 - F(501, 1000) * (simple_hi + f_hi)
    simple19 = 1 - (1 - d_hi) * (
        simple_empty**R + R * down(v - next_packets) / 2 * simple_empty ** (R - 1)
    )
    simple18 = 1 - (1 - down(v) / 2) ** R - RISK
    # Allow an arbitrary assignment from the same three fixed mechanisms.
    script31lo = iid_bounds(law, R, 4)[0] - R * risk_g
    script31hi = iid_bounds(law, R, 5)[1] + R * risk_g
    script32lo = iid_bounds(law, M, 4)[0] - M * risk_g
    script32hi = iid_bounds(law, M, 5)[1] + M * risk_g
    results = {
        "group_emission": ("exact", EMIT),
        "clean_9_given_emission": ("exact", marked(9) / EMIT),
        "at_least_7_groups": ("exact", tail(64, 7, EMIT)),
        "at_least_14_groups": ("exact", next_packets),
        "first_clean_packet": ("exact", v),
        "fast_any_original_trigger": ("upper", 1 - (1 - up(single_fast)) ** (14 + 31 * 8)),
        "fast_any_arbitrary_choice": ("upper", 1 - (1 - up(single_fast)) ** (32 * 14)),
        "online_joint18_first_packet_only": ("lower", simple18),
        "online_report19_first_packet_only": ("upper", simple19),
        "online_joint18": ("lower", online18),
        "online_report18": ("upper", online18_hi),
        "online_joint19": ("lower", online19_lo),
        "online_report19": ("upper", online19_hi),
        "scripts31_joint72_first_packet_only": ("lower", tail(R, 4, down(v)) - R * risk_g),
        "scripts31_joint72": ("lower", script31lo),
        "scripts31_report90": ("upper", script31hi),
        "after_direct_short_joint72": ("lower", script31lo - risk_f / (1 - d_hi)),
        "after_direct_short_report73": ("upper", script31hi + d_hi / (1 - d_hi)),
        "scripts32_joint72": ("lower", script32lo),
        "scripts32_report90": ("upper", script32hi),
        "adaptive31_LG_report73": ("upper", envelope(law, R, FILTER)),
        "adaptive31_DLG_report73": ("upper", envelope(law, R, DIREC)),
        "adaptive32_DLG_report73": ("upper", envelope(law, M, DIREC)),
    }
    for k in (
        "online_joint18",
        "online_joint18_first_packet_only",
        "scripts31_joint72",
        "after_direct_short_joint72",
        "scripts32_joint72",
    ):
        assert results[k][1] >= F(99, 100), k
    for k in (
        "online_report19",
        "online_report19_first_packet_only",
        "scripts31_report90",
        "after_direct_short_report73",
        "adaptive32_DLG_report73",
    ):
        assert results[k][1] < F(99, 100), k
    return results


def outward(x, direction, bits=17):
    val, rem = divmod(x.numerator * 10**bits, x.denominator)
    if direction == "upper" and rem:
        val += 1
    return f"{val // 10**bits}.{val % 10**bits:0{bits}d}"


def run(out=None):
    import csv

    simple = one_frame(all_clean=True)
    law = one_frame(all_clean=False)
    results = summary(law)
    if out is not None:
        out.mkdir(exist_ok=True, parents=True)
        with (out / "script_arm.csv").open("w", encoding="utf8", newline="") as fp:
            wr = csv.writer(fp, lineterminator="\n")
            wr.writerow(["quantity", "lower", "upper"])
            for name, (direction, x) in results.items():
                wr.writerow(
                    [
                        name,
                        outward(x, "lower") if direction != "upper" else "",
                        outward(x, "upper") if direction != "lower" else "",
                    ]
                )
        with (out / "credited_frame.csv").open("w", encoding="utf8", newline="") as fp:
            wr = csv.writer(fp, lineterminator="\n")
            wr.writerow(
                [
                    "credited_packets",
                    "all_clean_lower",
                    "all_clean_upper",
                    "closer_adjusted_lower",
                    "closer_adjusted_upper",
                ]
            )
            for j in range(10):
                vals = [j]
                for v, b in (simple, law):
                    x = F(v[j], b)
                    vals.extend([outward(x, d, 54) for d in ["lower", "upper"]])
                wr.writerow(vals)
    for name, (direction, x) in results.items():
        print(name, direction, outward(x, direction))
    return results


if __name__ == "__main__":
    from argparse import ArgumentParser
    from pathlib import Path

    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, help="optional CSV directory")
    run(parser.parse_args().out)
