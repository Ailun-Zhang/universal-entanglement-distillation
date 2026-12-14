"""Shortened binary BCH checks for the optional mixed-noise circuit.

The columns contain the nine odd moments at consecutive nonzero field
points. A syndrome pivot is a physical Bell pair. Its own bit error is a
coordinate of the same codeword, not an ideal auxiliary entangled state.
"""

from functools import lru_cache

M = 10
T = 9
RED = 0x409  # X^10+X^3+1
N = (1 << M) - 1
R = M * T


def field_tables():
    p = 1
    exps = []
    logs = [0] * (N + 1)
    for j in range(N):
        exps.append(p)
        logs[p] = j
        p <<= 1
        if p > N:
            p ^= RED
    assert p == 1 and len(set(exps)) == N
    return exps * 2, logs


EXP, LOG = field_tables()


def mul(a, b):
    return EXP[LOG[a] + LOG[b]] if a and b else 0


def moment_column(i):
    return sum(EXP[(i * (2 * j + 1)) % N] << (M * j) for j in range(T))


def solve(matrix, rhs):
    """Solve a square linear system in GF(1024); return None if singular."""
    rows = [list(vec) + [y] for vec, y in zip(matrix, rhs)]
    for col in range(len(rows)):
        pivot = next((i for i in range(col, len(rows)) if rows[i][col]), None)
        if pivot is None:
            return None
        rows[col], rows[pivot] = rows[pivot], rows[col]
        inv = EXP[N - LOG[rows[col][col]]]
        base = [mul(inv, z) for z in rows[col]]
        rows[col] = base
        for i, row in enumerate(rows):
            if i != col and row[col]:
                rows[i] = [v ^ mul(row[col], u) for u, v in zip(base, row)]
    return [v[-1] for v in rows]


@lru_cache(None)
def systematic(length):
    """Represent the data columns in the basis of the first R columns."""
    if not R < length <= N:
        raise ValueError("bad BCH size")
    basis = {}
    result = []
    for i in range(length):
        col = moment_column(i)
        bits = 0
        while col:
            r = col.bit_length() - 1
            if r not in basis:
                break
            v, b = basis[r]
            col ^= v
            bits ^= b
        if i < R:
            assert col
            basis[col.bit_length() - 1] = (col, bits ^ (1 << i))
        else:
            assert not col
            result.append(bits)
    return result


def decode(syndrome, length):
    """Power-sum decoding. Includes bit errors in the syndrome pairs."""
    packed = 0
    for i, value in enumerate(syndrome):
        if value:
            packed ^= moment_column(i)
    if not packed:
        return []
    sums = [0]
    for r in range(1, 2 * T + 1):
        if r % 2:
            sums.append((packed >> (M * (r // 2))) & N)
        else:
            sums.append(mul(sums[r // 2], sums[r // 2]))
    for t in range(1, T + 1):
        coeff = solve([sums[i + 1 : i + t + 1] for i in range(t)], sums[t + 1 : 2 * t + 1])
        if coeff is None:
            continue
        support = []
        observed = 0
        for i in range(length):
            x = EXP[i]
            val = 1
            for c in reversed(coeff):
                val = mul(val, x) ^ c
            if not val:
                support.append(i)
                observed ^= moment_column(i)
        if observed == packed and len(support) == t:
            return support
    return None
