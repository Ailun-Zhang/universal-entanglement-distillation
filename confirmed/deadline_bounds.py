"""Certified probabilities for the deadline comparisons.

For true lag d and rival h, track the margin W_h-W_d directly on
the binary innovation Markov chain. All credited masses are rounded down.
Upper-clipping the margin only hurts the true candidate and paths exiting
the bottom are charged as failures. Multiple deadlines share one sweep.
"""

import csv
from pathlib import Path

import numpy as np
from blind_buffer import CAPS, D, deadline

SCALE = 1 << 58
LO, HI = -32, 32


def contest(d, h, b=50):
    """Conditional reversals have probability 1/b."""
    assert 3 <= b <= 60
    assert 1 <= d <= D and 1 <= h <= D and h != d
    times = {c: min(deadline(c, d), deadline(c, h)) for c in CAPS}
    k = max(d, h)
    ids = np.arange(1 << k)

    def discrepancies(j):
        return np.bitwise_count((ids ^ (ids >> j)) & ((1 << (k - j)) - 1)).astype(np.int16)

    wd = discrepancies(d)
    init = discrepancies(h) - wd
    weights = np.array(
        [SCALE * (b - 1) ** (k - d - r) // ((1 << d) * b ** (k - d)) for r in range(k - d + 1)],
        dtype=np.uint64,
    )
    law = np.zeros((len(ids), HI - LO + 1), dtype=np.uint64)
    law[ids, init - LO] = weights[wd]
    moves = []
    for src in [ids >> 1, (ids >> 1) + (1 << (k - 1))]:
        bit = ids & 1
        f = ((src >> (d - 1)) & 1) ^ bit
        delta = (((src >> (h - 1)) & 1) ^ bit) - f
        for a in [-1, 0, 1]:
            for w in (0, 1):
                dest = ids[(f == w) & (delta == a)]
                if len(dest):
                    moves.append((dest, src[dest], a, 1 if w else b - 1))
    # The total numerator is at most 60*SCALE < 2^64 even before division.
    records = {}
    ok = 4 * np.arange(LO, HI + 1) + h - d >= int(h < d)
    for j in range(k + 1, max(times.values()) + 1):
        out = np.zeros_like(law)
        for to, fr, step, weight in moves:
            if step == 0:
                out[to] += law[fr] * weight
            elif step < 0:
                out[to, :-1] += law[fr, 1:] * weight
            else:
                out[to, 1:] += law[fr, :-1] * weight
                out[to, -1] += law[fr, -1] * weight
        law = out // b
        if j in times.values():
            assert int(law.sum()) <= SCALE
            records[j] = SCALE - int(law[:, ok].sum())
    return [(c, d, h, t, records[t], SCALE) for c, t in times.items()]


def write(out_file, b=50):
    with Path(out_file).open("w", encoding="utf8", newline="") as fp:
        table = csv.writer(fp, lineterminator="\n")
        table.writerow("cap true_lag other_lag deadline upper_numerator denominator".split())
        for d in range(1, D + 1):
            for h in range(1, D + 1):
                if d != h:
                    table.writerows(contest(d, h, b))
            fp.flush()
            print("pilot bounds, d =", d, flush=True)


if __name__ == "__main__":
    import argparse

    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument(
        "--out", type=Path, default=Path(__file__).with_name("deadline_errors.csv")
    )
    options = args.parse_args()
    write(options.out)
