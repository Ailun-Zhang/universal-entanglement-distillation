"""Probability bounds for the two sign-only lag estimators in delivery.py.

Integer weights are always rounded down. Only lower bounds on identified
success mass are subtracted from one. No continuous optimization, extrapolated
autocorrelation length, Monte Carlo or independent-window assumption is used.
"""

from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import comb

import numpy as np
from delivery import PROFILES, windows

Q = 1 << 56
P = F(1, 50)


def scale_by(x, q):
    """Exact floor(x*q/2**32) without forming a possibly 88-bit product."""
    v = np.uint64(q)
    return ((x >> 32) * v) + (((x & np.uint64(2**32 - 1)) * v) >> 32)


def propagate(old, d, jump, a, b):
    """Evolve each of the d independent sign chains across an unscored gap."""
    z = old.copy()
    for r in range(d):
        # Index bit zero is the most recently observed sign.
        steps = (jump + r) // d
        if steps == 0:
            continue
        num = (b - 2 * a) ** steps
        den = b**steps
        same = (2**31 * (den + num)) // den
        flip = (2**31 * (den - num)) // den
        dst = z.reshape(-1, 2, 1 << r, z.shape[-1])
        dst[:] = scale_by(dst, same) + scale_by(dst[:, ::-1], flip)
    k = jump % d
    if k:
        src = np.arange(1 << d)
        result = np.empty_like(z)
        result[((src << k) & ((1 << d) - 1)) | (src >> (d - k))] = z
        return result
    return z


def add_shifted(target, index, source, shift):
    if shift > 0:
        target[index, shift:] += source[:, :-shift]
    elif shift < 0:
        target[index, :shift] += source[:, -shift:]
    else:
        target[index, :] += source


def rival(d, h, n=1024, spec=PROFILES["blind"], p=P, maxflip=21):
    """Bound the chance that h beats d, with smaller lags breaking ties.

    The tracked margin W_h-W_d changes by -1,0 or 1 for each common
    comparison. Any route exiting at the top already wins unless W_d
    exceeds maxflip somewhere. Paths exiting at the bottom receive no
    success credit. The caller charges the one shared binomial tail.
    """
    a, b = p.as_integer_ratio()
    width = spec.width
    assert 0 < d <= spec.cap < width and 0 < h <= spec.cap and h != d
    assert 0 < 2 * a <= b and 2 * b * Q < 2**64 and maxflip >= spec.cap
    H = max(d, h)
    count = 1 << H
    hist = np.arange(count)
    cutoff = (0 if spec.common else d - h) - int(h > d)
    unscored = spec.cap - H if spec.common else 0
    zmin = -maxflip
    zmax = cutoff + maxflip + H
    L = zmax - zmin + 1

    def initpart(k):
        return np.bitwise_count(
            ((hist ^ (hist >> k)) & ((1 << (H - k)) - 1)).astype(np.uint32)
        ).astype(int)

    wd, wh = initpart(d), initpart(h)
    probs = np.zeros(count, dtype=np.uint64)
    for k in range(H - d + 1):
        probs[wd == k] = Q * a**k * (b - a) ** (H - d - k) // ((1 << d) * b ** (H - d))
    states = np.zeros((count, L), dtype=np.uint64)
    states[hist, (0 if spec.common else wh - wd) - zmin] = probs
    transitions = []
    for bit in (0, 1):
        f = ((hist >> (d - 1)) & 1) ^ bit
        g = ((hist >> (h - 1)) & 1) ^ bit
        for x, y in product((0, 1), repeat=2):
            src = hist[(f == x) & (g == y)]
            dst = (2 * src + bit) % count
            # Fixing both predictions fixes the shifted-out bit.
            assert len(dst) == len(np.unique(dst))
            transitions.append((src, dst, y - x, a if x else b - a))
    starts = windows(n, spec)
    high = 0
    for wi, j in enumerate(starts):
        if wi:
            gap = j - (starts[wi - 1] + width)
            assert gap >= 0
            z = states.reshape(-1, 1 << d, L).sum(axis=0)
            z = propagate(z, d, gap + d + unscored, a, b)
            if h > d:
                # Only the true lag scores in the next H-d positions.
                for _ in range(H - d):
                    prev = np.arange(len(z))
                    same = 2 * prev + ((prev >> (d - 1)) & 1)
                    diff = same ^ 1
                    nxt = np.zeros((2 * len(z), L), dtype=np.uint64)
                    nxt[same] = z * (b - a) // b
                    if spec.common:
                        nxt[diff] = z * a // b
                    else:
                        nxt[diff, :-1] = z[:, 1:] * a // b
                    z = nxt
                states = z
            elif spec.common:
                states = z
            else:
                # Only the rival scores on positions h,...,d-1.
                states = np.zeros_like(z)
                for r in range(H - h + 1):
                    idx = hist[wh == r]
                    if r:
                        high += int(z[idx, -r:].sum())
                    add_shifted(states, idx, z[idx], r)
        for _ in range(width - H - unscored):
            nxt = np.zeros_like(states)
            for src, dst, delta, weight in transitions:
                if delta > 0:
                    high += int(states[src, -1].sum()) * weight // b
                add_shifted(nxt, dst, states[src] * weight, delta)
            states = nxt // b
        assert high + int(states.sum()) <= Q
    success = high + int(states[:, cutoff + 1 - zmin :].sum())
    return 1 - F(success, Q)


def pilot_bound(d, n=1024, spec=PROFILES["blind"], p=P, maxflip=21):
    """Union bound over the rival lags, with one exceptional-event charge."""
    a, b = p.as_integer_ratio()
    length = spec.windows * (spec.width - (spec.cap if spec.common else d))
    tail = F(
        b**length
        - sum(
            comb(length, k) * a**k * (b - a) ** (length - k)
            for k in range(min(length, maxflip) + 1)
        ),
        b**length,
    )
    return min(
        1,
        sum(rival(d, h, n, spec, p, maxflip) for h in range(1, spec.cap + 1) if h != d) + tail,
    )


@lru_cache(None)
def short_bound(q=F(0), n=1024, d=8, p=P):
    """Three spread windows. q is the additional per-site phase-slip rate.

    Dominate each conditional window law by its stationary law on events
    invariant under a common sign inversion. The (much smaller) product-law
    error is evaluated before multiplying by the mixing penalty.
    """
    spec = PROFILES["short"]
    g = spec.width
    a, b = p.as_integer_ratio()
    c, e = q.as_integer_ratio()
    scale = 1 << 55
    assert 0 <= 2 * c <= e and 0 < d <= spec.cap < g and scale * 2 * e < 2**64
    words = np.arange(1 << g, dtype=np.uint32)

    def mismatches(h, start):
        return np.bitwise_count((words ^ (words >> h)) & ((1 << (g - start)) - 1)).astype(
            np.int8
        )

    wt = mismatches(d, d)
    vals = np.array(
        [
            (scale * a**k * (b - a) ** (g - d - k)) // ((1 << d) * b ** (g - d))
            for k in range(g - d + 1)
        ],
        dtype=np.uint64,
    )
    mass = vals[wt]
    if c:
        for j in range(g):
            z = mass.reshape(-1, 2, 1 << j)
            z[:] = ((e - c) * z + c * z[:, ::-1]) // e
    assert int(mass.sum()) <= scale
    true = mismatches(d, spec.cap)
    gap = min(b0 - a0 - g for a0, b0 in zip(windows(n, spec), windows(n, spec)[1:]))
    r = (1 - 2 * p) ** (1 + gap // d)
    factor = (((1 + r) ** d + (1 - r) ** d) / 2) ** (spec.windows - 1)
    err = F()
    for h in range(1, spec.cap + 1):
        if h == d:
            continue
        diff = mismatches(h, spec.cap) - true
        width = g - spec.cap
        row = np.array(
            [int(mass[diff == j].sum()) for j in range(-width, width + 1)], dtype=object
        )
        total = np.array([1], dtype=object)
        for _ in range(spec.windows):
            total = np.convolve(total, row)
        threshold = width * spec.windows + int(h < d)
        err += 1 - F(sum(total[threshold:]), scale**spec.windows)
    return min(F(1), err * factor)
