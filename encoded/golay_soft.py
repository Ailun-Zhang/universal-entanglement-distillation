"""Two levels of the [[23,1,7]] CSS code with soft binary decisions.

Input and output are logical qubits. Encoding and the output recovery are
ideal interfaces. No stabilizer extraction circuitry or noisy ancillas for
these interfaces are charged to the streaming receiver.
"""

from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import comb, isqrt

N = 1024
LOCAL = F(1, 10000)
MASK = (1 << 23) - 1
G = 0xAE3
CHECK = G ^ (G << 1)
ROWS = tuple(CHECK << i for i in range(11))
EVEN = [0]
for c in ROWS:
    EVEN += [x ^ c for x in EVEN]
ODD = [x ^ MASK for x in EVEN]
NWORDS = 23 * 23


def parity(x):
    return x.bit_count() & 1


def syndrome(x):
    return sum(parity(x & c) << i for i, c in enumerate(ROWS))


def verify_code():
    assert len(set(EVEN)) == 2048 and len(set(EVEN + ODD)) == 4096
    assert all(not syndrome(c) for c in EVEN + ODD)
    assert all(c.bit_count() % 4 == 0 for c in EVEN)
    assert Counter(c.bit_count() for c in ODD) == Counter({7: 253, 11: 1288, 15: 506, 23: 1})
    assert min(c.bit_count() for c in EVEN[1:] + ODD) == 7


def cosets():
    out = {}
    for w in range(4):
        for choice in combinations(range(23), w):
            z = sum(1 << i for i in choice)
            s = syndrome(z)
            assert s not in out
            out[s] = z
    assert len(out) == 2048
    return out


LEADERS = cosets()


@lru_cache(None)
def enumerators():
    """All 8,388,608 binary words accounted for once, not by symmetry."""
    tables = {}
    for s, z in LEADERS.items():
        counts = [0] * 24
        for a in EVEN:
            w = (a ^ z).bit_count()
            counts[w] += 1
            counts[23 - w] += 1
        k = z.bit_count()
        assert tables.setdefault(k, counts) == counts
    for w in range(24):
        assert sum(comb(23, k) * row[w] for k, row in tables.items()) == comb(23, w)
    return tables


def inner_masses(theta):
    """Joint weights of a single syndrome and parity, by leader weight."""
    a, b = theta.as_integer_ratio()
    q = [a**w * (b - a) ** (23 - w) for w in range(24)]
    rows = []
    for k in range(4):
        row = enumerators()[k]
        rows.append(tuple(sum(row[j] * q[j] for j in range(bit, 24, 2)) for bit in (0, 1)))
    assert sum(comb(23, k) * sum(pair) for k, pair in enumerate(rows)) == b**23
    return rows, b**23


def max_posterior(inner_syndromes, outer_syndrome, theta):
    """Estimate the final logical error bit from both levels of syndromes.

    For a measurement take inner_syndromes from the 23 raw inner words
    and outer_syndrome from their vector of parities. XOR this estimate
    into the parity of all 529 observed bits. The same estimator applies
    to each binary component of an ideal CSS output recovery.
    """
    assert len(inner_syndromes) == 23
    weights, _ = inner_masses(theta)
    rows = [weights[LEADERS[s].bit_count()] for s in inner_syndromes]
    sums = [0, 0]
    z = LEADERS[outer_syndrome]
    for v in EVEN + ODD:
        u = v ^ z
        value = 1
        for j, row in enumerate(rows):
            value *= row[(u >> j) & 1]
        sums[parity(u)] += value
    return int(sums[1] > sums[0])


def read_error(copies=9):
    assert copies % 2 == 1
    return F(
        sum(comb(copies, i) * 99 ** (copies - i) for i in range(copies // 2 + 1, copies + 1)),
        100**copies,
    )


def channel(gates, rate=LOCAL, copies=9):
    r = read_error(copies) if copies else F(0)
    return (1 - (1 - F(16, 15) * rate) ** gates * (1 - 2 * r)) / 2


def round_up(x, bits=52):
    return F(-(-(1 << bits) * x.numerator // x.denominator), 1 << bits)


@lru_cache(None)
def soft_bound(theta):
    rows, den = inner_masses(theta)
    scale = 1 << 92
    z = F()
    for k, (a, b) in enumerate(rows):
        up = isqrt(a * b * scale * scale) + 1
        z += F(2 * comb(23, k) * up, den * scale)
    z = round_up(z, 76)
    return z, min(F(1, 2), (253 * z**7 + 1288 * z**11 + 506 * z**15 + z**23) / 2)


def failure(gates, cap, packets, rate=LOCAL, copies=9):
    # Measured binary bits and unmeasured X and Z corrections each
    # consume one union-bound slot. Never condition faults on the noisy path.
    theta = round_up(channel(gates, rate, copies))
    z, p = soft_bound(theta)
    _, r = soft_bound(round_up(read_error(copies)))
    touched = 4 * packets * (cap - 1)
    return theta, z, p, touched * p + 2 * N * r


if __name__ == "__main__":
    verify_code()
    for c, j, h in [(20, 16, 333), (22, 15, 396), (32, 13, 500)]:
        result = failure(h, c, j)
        ideal = j * F(4 ** (c - 1 - 12) - 1, 4 ** (c - 1) - 1)
        print(c, h, *map(float, result), "risk", float(ideal + result[-1]))
        assert ideal + result[-1] < F(1, N * N)
