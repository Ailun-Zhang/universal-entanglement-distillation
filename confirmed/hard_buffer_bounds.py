"""All twelve lags, fixed receiver, exact arithmetic.

Run deadline_bounds.py once before this script. Integer counts are used
throughout. The optional gate-flag survival probabilities are rounded
down, then the missing mass is assigned a zero contribution.
"""

import csv
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from math import comb
from pathlib import Path

from blind_buffer import CAPS, D, N, Q, deadline, intervals, packets, size

BASE = Path(__file__).resolve().parent
FLAGS = F(1, 10000)
READ = F(2 * N * sum(comb(9, i) * 99 ** (9 - i) for i in range(5, 10)), 100**9)
TARGET = F(99, 100)
PREC = 1 << 80


def read_pilot(path):
    masses = {}
    with Path(path).open(encoding="utf8") as fp:
        for row in csv.DictReader(fp):
            c, d, h, t, e, b = map(int, row.values())
            assert c in CAPS and 1 <= d <= D and 1 <= h <= D and d != h
            assert t == min(deadline(c, d), deadline(c, h))
            assert b == 1 << 58 and 0 <= e <= b and (c, d, h) not in masses
            masses[c, d, h] = F(e, b)
    assert len(masses) == len(CAPS) * D * (D - 1)
    return {
        (c, d): sum(masses[c, d, h] for h in range(1, D + 1) if h != d)
        for c in CAPS
        for d in range(1, D + 1)
    }


def split_weights(edges, where):
    """Number of measured interior signs if edge where is the only flip."""
    left, right = 0, edges
    n = 0
    while right - left > 1:
        n += 1
        t = (left + right) // 2
        if where > t:
            left = t
        else:
            right = t
    return edges - 1 - n


def open_law(cap, d):
    total = Counter({0: 1})
    for group in intervals(0, cap - 1, d):
        e = len(group) - 1
        add = Counter({e - 1: 49**e})
        for i in range(1, e + 1):
            add[split_weights(e, i)] += 49 ** (e - 1)
        nxt = Counter()
        for x, a in total.items():
            for y, b in add.items():
                nxt[x + y] += a * b
        total = nxt
    return total


def close_law(d):
    total = Counter({1: 1})
    for group in intervals(0, Q, d):
        e = len(group) - 1
        nxt = Counter()
        for w, z in total.items():
            nxt[w] += z * 49**e
            nxt[w * e] += z * e * 49 ** (e - 1)
        total = nxt
    out = Counter()
    for w, z in total.items():
        out[(w - 1).bit_length()] += z
    return out


def gate_bound(m, r, mean=True):
    """Number per laboratory. mean=True bounds the mean, rounded up."""
    k = m - Q
    assert k > r >= 0
    extra = r * (2 * k - r - 1) // 2
    # Each checked coordinate of an n-qubit Clifford uses <=2(n-1)
    # entanglers, with mean <=3(n-1)/2. The same factor 3/4 applies
    # to the optional random Pauli sign checks.
    work = Q * (2 * m - Q - 1) + extra
    return Q + ((3 * work + 3) // 4 if mean else work)


@lru_cache(None)
def no_flag(ngates, f):
    return (PREC * (f.denominator - f.numerator) ** (2 * ngates)) // (
        f.denominator ** (2 * ngates)
    )


def packet_law(cap, d, f=F(0), mean=True):
    den = PREC * 50 ** size(cap, d)
    goals = Counter()
    for m, x in open_law(cap, d).items():
        for r, y in close_law(d).items():
            if m <= Q + r:
                continue
            goals[m - Q - r] += x * y * no_flag(gate_bound(m, r, mean), f)
    goals[0] = den - sum(goals.values())
    assert 0 <= goals[0] <= den
    return goals, den


def entire(cap, d, f, mean=True):
    single, den = packet_law(cap, d, f, mean)
    a = [1]
    for _ in range(packets(cap)):
        v = [0] * (len(a) + cap - 1 - Q)
        for x, n in enumerate(a):
            for y, k in single.items():
                v[x + y] += n * k
        a = v
    assert sum(a) == den ** packets(cap)
    return a, sum(a)


def lower(law, cap, pe, goal):
    masses, den = law
    return (1 - pe) * F(sum(masses[goal:]), den) - READ - F(packets(cap), 4**Q)


def guarantee(law, cap, pe):
    masses, den = law
    floor = (TARGET + READ + F(packets(cap), 4**Q)) / (1 - pe)
    total = 0
    for i in range(len(masses) - 1, 0, -1):
        total += masses[i]
        if total * floor.denominator >= floor.numerator * den:
            return i
    return 0


def decimal(q, upper=False, k=13):
    u, v = divmod(q.numerator * 10**k, q.denominator)
    u += int(upper and v != 0)
    return f"{u // 10**k}.{u % 10**k:0{k}d}"


def table(path=BASE / "deadline_errors.csv"):
    pilot = read_pilot(path)
    for c in CAPS:
        for f in (F(0), FLAGS):
            laws = {d: entire(c, d, f) for d in range(1, D + 1)}
            thresholds = {d: guarantee(laws[d], c, pilot[c, d]) for d in laws}
            all_lag = min(thresholds.values())
            print(
                f"C={c}, local flag={f}, all lags={all_lag}, each={list(thresholds.values())}",
                flush=True,
            )
            for d in laws:
                v = lower(laws[d], c, pilot[c, d], all_lag)
                assert v >= TARGET
                yield [
                    c,
                    str(f),
                    d,
                    packets(c),
                    deadline(c, d),
                    size(c, d),
                    decimal(pilot[c, d], True),
                    thresholds[d],
                    all_lag,
                    decimal(v),
                    decimal(F(packets(c), 4**Q), True, 24),
                ]


if __name__ == "__main__":
    import argparse

    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--pilot", type=Path, default=BASE / "deadline_errors.csv")
    cli.add_argument("--out", type=Path, default=BASE / "hard_buffer.csv")
    options = cli.parse_args()
    with options.out.open("w", encoding="utf8", newline="") as fp:
        out = csv.writer(fp, lineterminator="\n")
        out.writerow(
            "cap local_flag_rate actual_lag packets deadline packet_sites "
            "pilot_upper individual_bound uniform_bound joint_lower risk_upper".split()
        )
        out.writerows(table(options.pilot))
