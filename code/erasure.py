"""Finite length upper bounds after a common permutation with an erased seed.

The two qubits of each pair travel together. We keep no classical copy of
the permutation. This file evaluates the elementary fractional test bound,
not an assertion of LOCC achievability.
"""

from fractions import Fraction as F
from functools import lru_cache
from math import comb


@lru_cache(None)
def lane(n, p):
    """Markov-binomial generating function with its common denominator."""
    a, b = p.as_integer_ratio()
    left, right = [1, 0], [0, 1]
    for _ in range(n - 1):
        left, right = (
            [(b - a) * x + a * y for x, y in zip(left, right)] + [0],
            [0] + [a * x + (b - a) * y for x, y in zip(left, right)],
        )
    den = 2 * b ** (n - 1)
    sums = [x + y for x, y in zip(left, right)]
    assert sum(sums) == den and sums == sums[::-1]
    return sums, den


def weight_law(n, d, p):
    """The d residue chains are independent; multiply integer polynomials.

    A radix larger than the complete denominator rules out all carries,
    also in every intermediate product. This is Kronecker substitution.
    """
    parts = [lane(1 + (n - 1 - j) // d, p) for j in range(min(n, d))]
    den = 1
    for _, v in parts:
        den *= v
    size = (den.bit_length() + 7) // 8
    poly = 1
    for coeff, _ in parts:
        poly *= int.from_bytes(b"".join(k.to_bytes(size, "little") for k in coeff), "little")
    raw = poly.to_bytes((n + 1) * size, "little")
    nums = [int.from_bytes(raw[k : k + size], "little") for k in range(0, len(raw), size)]
    assert sum(nums) == den and nums == nums[::-1]
    return nums, den


def np_ceiling(weights, numer, uniform, alpha):
    """Fractional likelihood-ratio test at size alpha, sorted exactly."""
    common = sum(uniform)
    assert sum(weights) == numer
    rank = sorted(range(len(uniform)), key=lambda i: F(weights[i], uniform[i]), reverse=True)
    left = F(common) * alpha
    picked = 0
    for i in rank:
        if left <= 0:
            break
        x = min(left, uniform[i])
        picked += F(weights[i] * x, uniform[i])
        left -= x
    return picked / numer


def test_bounds(n=1024, d=8, p=F(1, 50), r=1):
    """Joint success at r after forgetting all order information."""
    counts, den = weight_law(n, d, p)
    fair = [comb(n, i) for i in range(n + 1)]
    return tuple(
        np_ceiling(counts, den, fair, min(F(1), a))
        for a in (F(1, n * n * ((1 << r) - 1)), F(1, 1 << r))
    )


def shuffled_data(n=1024, d=8, p=F(1, 50)):
    counts, den = weight_law(n, d, p)
    for w, mass in enumerate(counts):
        yield (w, f"{float(F(mass, den)):.13e}", f"{float(F(comb(n, w), 1 << n)):.13e}")


if __name__ == "__main__":
    print(tuple(float(x) for x in test_bounds()))
