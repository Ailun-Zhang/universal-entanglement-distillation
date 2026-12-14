"""Independent block-of-three calculation using exact rational arithmetic.

Twenty accepted groups fill exactly three packets. Split only on the
mixture bits of the two groups that are shared between adjacent packets.
No inclusion-exclusion is used. This is a cross-check, not a simulation.
"""

from fractions import Fraction as F
from itertools import product
from math import comb
from script_arm import one_frame, EMIT, NU, IDEAL


def convolve(first, second):
    out = [F(0)] * (len(first) + len(second) - 1)
    for i, x in enumerate(first):
        for j, y in enumerate(second):
            out[i + j] += x * y
    return out


def trial(clean):
    ideal = IDEAL

    def marked(n, k, zero):
        if zero:
            return (1 - NU) ** (2 * k)
        return F(1, 4**n) * ((1 - NU) ** (2 * k) if clean else 1)

    def averaged(k):
        return ideal * marked(9, k, True) + (1 - ideal) * marked(9, k, False)

    mixtures = [[F(0)] * (j + 1) for j in range(4)]
    for x, y in product((True, False), repeat=2):
        mix = (ideal if x else 1 - ideal) * (ideal if y else 1 - ideal)
        a = averaged(0) ** 4 * averaged(6) * averaged(9) * marked(6, 6, x)
        b = marked(3, 0, x) * averaged(0) ** 4 * averaged(9) ** 2 * marked(3, 3, y)
        c = marked(6, 0, y) * averaged(0) ** 3 * averaged(3) * averaged(9) ** 2
        poly = [mix]
        for j in range(4):
            for i, p in enumerate(poly):
                mixtures[j][i] += p
            if j < 3:
                hit = (a, b, c)[j]
                poly = convolve(poly, [1 - hit, hit])
    masses = [F(0)] * 10
    for j in range(65):
        masses[3 * j // 20] += comb(64, j) * EMIT**j * (1 - EMIT) ** (64 - j)
    exact, den = one_frame(clean)
    verify = [F(0)] * 10
    full = [F(1)]
    for j in range(10):
        if j > 0 and j % 3 == 0:
            full = convolve(full, mixtures[3])
        part = convolve(full, mixtures[j % 3])
        for i, p in enumerate(part):
            verify[i] += masses[j] * p
    assert all(v == F(a, den) for v, a in zip(verify, exact))
    return len(verify)


if __name__ == "__main__":
    print("Exact rational agreements:", sum(trial(x) for x in (True, False)))
