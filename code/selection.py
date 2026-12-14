"""Exact small-m checks and positive-coefficient evaluation of the selection moment.

The calculations condition independent Poisson counts on total m. This is
a numerical evaluation of the fixed-m multinomial law, with no Monte Carlo.
"""

from fractions import Fraction
from itertools import product
from math import ceil, exp, factorial, lgamma, log, sqrt

import numpy as np


def direct(m, j):
    """Exact rational answer by enumeration of all small count vectors."""
    # After summing all data/agree outcomes, each of them contributes
    # to total weight a = 3/4 + 1/(8j). Each disagreement has weight 1/(4j).
    a, b = Fraction(6 * j + 1, 8 * j), Fraction(1, 4 * j)
    answer = Fraction()
    for v in product(range(m + 1), repeat=j):
        k = sum(v)
        if k > m:
            continue
        ways = factorial(m) // factorial(m - k)
        for i in v:
            ways //= factorial(i)
        answer += ways * a ** (m - k) * b**k / (1 << min(v))
    return answer


def poisson(m, scale):
    """Poisson coefficients up to m. Terms above m cannot contribute."""
    pk = np.empty(m + 1)
    # Normalize a recurrence from the mode. This avoids both factorial
    # overflow and exponentiating a large negative mean at the left endpoint.
    pivot = min(m, int(scale))
    pk[pivot] = exp(-scale + pivot * log(scale) - lgamma(pivot + 1))
    for k in range(pivot, 0, -1):
        pk[k - 1] = pk[k] * k / scale
    for k in range(pivot, m):
        pk[k + 1] = pk[k] * scale / (k + 1)
    return pk


def selection_moments(sizes, j):
    """Return R(m,J), including the weight of *all* tied minimizers just once.

    For fixed arm h, change measure by exp(lambda*u - theta*X_h).
    Under the new law the three probabilities (h, each rival, remainder)
    equal 1/(8J), 1/(4J), (6J+1)/(8J). Partition ties by the first minimum.
    H(r) = sum_{a=0}^{r-1} A^a B^{r-1-a}, with A and B the Poisson polynomials
    for a rival >k and >=k. H(J) counts the J possible positions of h.
    """
    sizes = sorted(set(sizes))
    if not sizes or min(sizes) <= 0 or j < 1:
        raise ValueError("m and J must be positive")
    values = {}
    while sizes:
        # One generating polynomial gives the values for a band around mu.
        # Keep the conditioning mass well away from the floating-point tails.
        mu = sizes[0] + int(sqrt(sizes[0]))
        band = [m for m in sizes if m <= mu + int(sqrt(mu))]
        sizes = sizes[len(band) :]
        n = max(band)
        chosen = poisson(n, mu / (8 * j))
        other = poisson(n, mu / (4 * j))
        rest = poisson(n, mu * (6 * j + 1) / (8 * j))
        denom = poisson(n, mu)
        coefficients = np.zeros(n + 1)
        # Conditional on the total, each count is dominated by Bin(m,1/(4J)).
        # Bound the omission after summing all J possible tilted laws.
        # This truncation bound is separate from floating-point roundoff.
        last = min(n, ceil(mu / (4 * j) + 15 * sqrt(mu / (4 * j)) + 55))
        if last < n:
            threshold, mean = last + 1, n / (4 * j)
            bound = j * j * exp(-threshold * log(threshold / mean) + threshold - mean)
            assert threshold > mean and bound < 1e-30
        for k in range(min(n // j, last) + 1):
            ge = other[k : last + 1].copy()
            gt = ge.copy()
            gt[0] = 0.0
            lim = n - j * k + 1
            power = np.ones(1)
            h = np.ones(1)
            for _ in range(1, j):
                power = np.convolve(power, ge)[:lim]
                h = np.convolve(h, gt)[:lim] + power
            coefficients[j * k : j * k + len(h)] += chosen[k] * h
        for m in band:
            values[m] = float(np.dot(rest[: m + 1], coefficients[m::-1]) / denom[m])
    return values
