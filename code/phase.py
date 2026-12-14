"""Classical control for the phase-word stopping rule.

This module compiles the row of the table for any phase word. It does not
measure the phase word or simulate a macroscopic quantum state. A hardware
implementation would propose a row choice for each candidate and compare
Clifford syndromes. The library-size construction is information-theoretic.
"""

from __future__ import annotations

from collections.abc import Iterable
from fractions import Fraction as F
from math import comb
from random import Random

from delay import floorlog, rank


def innovation_rank(bits: str, lag: int) -> int:
    """One-based index of the innovations, ordered by weight then lexically."""
    if set(bits) - {"0", "1"} or not 0 < lag < len(bits):
        raise ValueError("expected a binary phase word and a positive proper lag")
    e = [int(x != y) for x, y in zip(bits[lag:], bits)]
    m = len(e)
    w = sum(e)
    index = 1 + sum(comb(m, k) for k in range(w))
    for i, bit in enumerate(e):
        if bit:
            # All strings with the current prefix followed by 0 come first.
            index += comb(m - i - 1, w)
            w -= 1
    return index


def include(volume, index):
    """Membership probability in a list with a fractional last entry."""
    return max(F(), min(F(1), volume - index + 1))


def assignments(cumulative):
    """Successive differences of nested lists, including the option to skip."""
    if not cumulative:
        return {0: F(1)}
    top = max(cumulative)
    result = {}
    prev = F()
    for length in range(top, 0, -1):
        weight = cumulative.get(length, prev)
        if not prev <= weight <= 1:
            raise ValueError("lists are not nested")
        if weight > prev:
            result[length] = weight - prev
        prev = weight
    result[0] = 1 - prev
    return result


def uncalibrated(bits: str, lags: Iterable[int] | None = None):
    """Figure 3 row. No flip probability, comparison interval or lag needed.

    Setting lags to a proper subset omits proposals without redistributing
    their mass. For the paper, use all lags (the default).
    """
    n = len(bits)
    if n <= 1:
        return {0: F(1)}
    tails = {}
    for d in range(1, n) if lags is None else lags:
        # These are complete phase labels. Break ties between the 2**d
        # initial words for each fixed innovation string in lexical order.
        i = ((innovation_rank(bits, d) - 1) << d) + int(bits[:d], 2) + 1
        v = F(2 << n, n * n * (n + 1) * d * (d + 1))
        for r in range(1, n + 1):
            v /= 2
            p = include(v, i)
            if p:
                tails[r] = max(tails.get(r, F()), p)
            elif i > 1:
                break
    return assignments(tails)


def minimax_row(
    bits: str,
    lag: int,
    gap: int,
    *,
    left=F(1, 50),
    right=F(1, 5),
    alpha=F(99, 100),
    c=F(23, 25),
):
    """Fixed-delay row for Figure 4. Use a certified gap and ratio c.

    The default c and the published gaps apply to d=8 and n=2^8,...,2^14.
    The interval and success target are known. The design point is unknown.
    This uses the conservative start k0 in the finite certificate.
    """
    n, m = len(bits), len(bits) - lag
    eps = F(1, n * n)
    tau = alpha / (1 - eps)
    B = eps * (1 << m)
    right_volume = rank(m, right, tau)[1]
    k0 = floorlog(B / right_volume)
    k1 = floorlog(1 + B / rank(m, left, alpha)[1])
    if k0 <= gap or not 0 < c <= 1:
        raise ValueError("use the positive-threshold finite certificate")
    if F(k1 - k0 + 2, 2) > c * (1 - F(1, 1 << k0)) * (1 << gap):
        raise ValueError("insufficient budget for these lengths")
    i = innovation_rank(bits, lag)
    tails = {}
    for u in range(k0, k1 + 1):
        size = min(right_volume, B / (c * ((1 << u) - 1)))
        tails[u - gap] = include(size, i)
    return assignments(tails)


def pick(weights, rng: Random):
    """Draw a row outcome exactly. Reuse neither this coin nor the Clifford."""
    left = F(1)
    for key, weight in weights.items():
        if not weight:
            continue
        rate = weight / left
        if rng.randrange(rate.denominator) < rate.numerator:
            return key
        left -= weight
    raise ValueError("row probabilities do not sum to one")
