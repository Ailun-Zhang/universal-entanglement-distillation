"""Optional uniform guarantee over a continuous range of reversal rates."""

import csv
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path

from blind_buffer import CAPS, Q, deadline, intervals, packets, size
from hard_buffer_bounds import (
    PREC,
    TARGET,
    decimal,
    gate_bound,
    guarantee,
    lower,
    no_flag,
    split_weights,
)

BASE = Path(__file__).resolve().parent


def pilot_rows(qden):
    name = "deadline_errors.csv" if qden == 50 else f"exact_den{qden}.csv"
    with (BASE / name).open(encoding="utf8") as f:
        ret = {}
        for row in csv.DictReader(f):
            c, d, h, t, e, z = map(int, row.values())
            assert t == min(deadline(c, d), deadline(c, h))
            ret[c, d, h] = F(e, z)
    assert len(ret) == 396
    return ret


@lru_cache(None)
def envelope(point_list):
    hits = [pilot_rows(i) for i in point_list]
    out = {}
    for c in CAPS:
        for d in range(1, 13):
            ratios = []
            for i in range(len(point_list) - 1):
                low, high = F(1, point_list[i]), F(1, point_list[i + 1])
                assert low < high
                # Arithmetic minus weighted harmonic mean.
                Z = 1 - (high - low) ** 2 / (4 * low * (1 - high))
                # All comparisons for this d use at most T_d observations.
                # The following Holder bound applies to the sum itself by
                # putting the rival index in the (counting) sample space.
                sums = [
                    sum(hits[j][c, d, h] for h in range(1, 13) if h != d) for j in (i, i + 1)
                ]
                ratios.append(max(sums) / Z ** (deadline(c, d) - d))
            out[c, d] = max(ratios)
    return out


def packet(cap, d, b, f):
    # Couple all flips to the worst p=1/b. Higher weight paths are never
    # credited. A flip deleted from a credited path only adds usable labels
    # and decreases checks. For gates upper-bound M by cap-1.
    a = Counter({0: 1})
    for seg in intervals(0, cap - 1, d):
        e = len(seg) - 1
        nxt = Counter()
        for k, v in a.items():
            nxt[k + e - 1] += v * (b - 1) ** e
            for i in range(1, e + 1):
                nxt[k + split_weights(e, i)] += v * (b - 1) ** (e - 1)
        a = nxt
    c = Counter({1: 1})
    for seg in intervals(0, Q, d):
        e = len(seg) - 1
        nxt = Counter()
        for k, v in c.items():
            nxt[k] += v * (b - 1) ** e
            nxt[k * e] += v * e * (b - 1) ** (e - 1)
        c = nxt
    goals = Counter()
    den = PREC * b ** size(cap, d)
    for m, x in a.items():
        for W, y in c.items():
            r = (W - 1).bit_length()
            if m <= Q + r:
                continue
            goals[m - Q - r] += x * y * no_flag(gate_bound(cap - 1, r), f)
    goals[0] = den - sum(goals.values())
    assert goals[0] >= 0
    end = [1]
    for _ in range(packets(cap)):
        tmp = [0] * (len(end) + cap - 1 - Q)
        for i, k in enumerate(end):
            for j, w in goals.items():
                tmp[i + j] += k * w
        end = tmp
    assert sum(end) == den ** packets(cap)
    return end, sum(end)


def certify(points):
    pilot = envelope(points)
    results = []
    for cap in CAPS:
        for f in (F(0), F(1, 10000)):
            laws = [packet(cap, d, points[-1], f) for d in range(1, 13)]
            targets = [guarantee(law, cap, pilot[cap, d]) for d, law in enumerate(laws, 1)]
            k = min(targets)
            value = min(lower(law, cap, pilot[cap, d], k) for d, law in enumerate(laws, 1))
            worst = max(pilot[cap, d] for d in range(1, 13))
            results.append(
                (points[0], points[-1], cap, str(f), k, decimal(value), decimal(worst, True))
            )
    return results


def generate():
    # Split at 1/50. Take the minimum only after combining the pilot and
    # productive suffix guarantees within each continuous subinterval.
    first = certify((60, 50))
    for den in (45, 40):
        second = certify((50, den))
        for i, j in zip(first, second):
            assert i[2:4] == j[2:4]
            yield [60, den, *i[2:4], min(i[4], j[4]), min(i[5], j[5]), max(i[6], j[6])]


if __name__ == "__main__":
    import argparse

    from deadline_bounds import write

    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--refresh", action="store_true", help="recompute auxiliary pilot tables")
    cli.add_argument("--out", type=Path, default=BASE / "interval_results.csv")
    cli.add_argument(
        "--data", type=Path, default=BASE, help="directory containing deadline_errors.csv"
    )
    opts = cli.parse_args()
    BASE = opts.data
    for b in [60, 45, 40]:
        path = BASE / f"exact_den{b}.csv"
        if opts.refresh or not path.exists():
            write(path, b)
    with opts.out.open("w", encoding="utf8", newline="") as fp:
        wr = csv.writer(fp, lineterminator="\n")
        wr.writerow(
            "p_low_den p_high_den cap local_flag uniform_count joint_lower pilot_upper".split()
        )
        for r in generate():
            assert F(r[5]) >= TARGET and r[4] > 0
            wr.writerow(r)
            print(*r, flush=True)
