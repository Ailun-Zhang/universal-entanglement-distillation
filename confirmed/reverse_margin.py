"""Independent, reverse-time certification of deadline error margins."""

import csv
from fractions import Fraction as F
from math import comb
from pathlib import Path

import numpy as np
from blind_buffer import CAPS, deadline

S = 1 << 58
Z = 36


def qlaw(d, h):
    hi = max(d, h)
    block = np.arange(1 << hi)
    # Opposite to the forward implementation: oldest sign stored at bit 0.
    t = (block >> (hi - d)) & 1
    oth = (block >> (hi - h)) & 1
    same = (block >> 1) | (t << (hi - 1))
    flip = same ^ (1 << (hi - 1))
    jump = (oth != t).astype(np.int32)
    start = (d - h - int(h > d)) // 4
    margin = np.arange(-Z, Z + 1)
    val = np.repeat(
        np.asarray(np.where(margin <= 0, S, 0), dtype=np.uint64)[None, :], len(block), axis=0
    )
    rates = {}
    target = {c: min(deadline(c, d), deadline(c, h)) for c in CAPS}
    wg = np.bitwise_count((block ^ (block >> d)) & ((1 << (hi - d)) - 1)).astype(np.int16)
    wh = np.bitwise_count((block ^ (block >> h)) & ((1 << (hi - h)) - 1)).astype(np.int16)
    idx = wh - wg - start + Z
    assert idx.min() >= 0 and idx.max() <= 2 * Z
    a = block[jump == 1]
    b = block[jump == 0]
    for t0 in range(hi + 1, max(target.values()) + 1):
        nxt = np.empty_like(val)
        nxt[b, :] = (49 * val[same[b], :] + val[flip[b], :] + 49) // 50
        nxt[a, 1:-1] = (49 * val[same[a], 2:] + val[flip[a], :-2] + 49) // 50
        nxt[a, 0] = (49 * val[same[a], 1] + S + 49) // 50
        nxt[a, -1] = (val[flip[a], -2] + 49) // 50
        val = nxt
        if t0 in target.values():
            assert int(val.max()) <= S
            x = val[block, idx]
            raw = sum(49 ** (hi - d - i) * sum(map(int, x[wg == i])) for i in range(hi - d + 1))
            su = F(raw, S * 2**d * 50 ** (hi - d))
            m = t0 - d
            rare = 1 - F(sum(comb(m, k) * 49 ** (m - k) for k in range(Z + 1)), 50**m)
            rates[t0] = su + rare
    return {c: rates[t] for c, t in target.items()}


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser()
    parser.add_argument("--data", type=Path, default=Path(__file__).resolve().parent)
    root = parser.parse_args().data
    scores = list(csv.DictReader((root / "deadline_errors.csv").open()))
    estimates = {
        (int(a["cap"]), int(a["true_lag"]), int(a["other_lag"])): F(
            int(a["upper_numerator"]), int(a["denominator"])
        )
        for a in scores
    }
    tests = []
    for d in range(1, 13):
        ans = {c: F(0) for c in CAPS}
        for h in range(1, 13):
            if h == d:
                continue
            for c, val in qlaw(d, h).items():
                delta = val - estimates[c, d, h]
                assert abs(delta) < F(1, 10**8), (c, d, h, float(delta))
                ans[c] += val
                tests.append((c, d, h, float(val), float(delta)))
        print(d, [float(ans[c]) for c in CAPS], flush=True)
    with (root / "reverse_margin.csv").open("w", encoding="utf8", newline="") as f:
        wr = csv.writer(f, lineterminator="\n")
        wr.writerow("cap d h backward_upper_display difference_display".split())
        wr.writerows(tests)
