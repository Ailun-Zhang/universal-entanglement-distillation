"""Selection tests: exact matrix products for four qubit pairs and counts."""

from fractions import Fraction as F
from functools import reduce
from itertools import product

import numpy as np
from selection import direct, selection_moments


def tensor(xs):
    return reduce(np.kron, xs)


def operators():
    identity = np.eye(4, dtype=np.int64)
    bell = np.array([1, 0, 0, 1], dtype=np.int64)
    rotated = np.array([1, 1, -1, 1], dtype=np.int64)
    # Bad effects multiplied by four. The success vectors are related by R_y.
    E = [4 * identity - 2 * np.outer(bell, bell), 4 * identity - np.outer(rotated, rotated)]
    assert all(np.array_equal(e @ e, 4 * e) for e in E)
    assert not np.array_equal(E[0] @ E[1], E[1] @ E[0])
    G = []
    for fixed in (0, 1):
        # One data outcome, then two outcomes (agree/disagree) for each test.
        # The fixed-code tilt is included, with a common denominator 64.
        terms = [32 * identity + E[fixed]]
        for j in (0, 1):
            terms.extend([16 * identity - 2 * E[j], E[j] if j == fixed else 2 * E[j]])
        assert np.array_equal(sum(terms), 64 * identity)
        G.append(terms)
    n = 4
    kept = [np.zeros((4**n, 4**n), np.int64) for _ in range(2)]
    discarded = [x.copy() for x in kept]
    for row in product(range(5), repeat=n):
        winner = int(row.count(2) > row.count(4))
        for fixed in (0, 1):
            contribution = tensor([G[fixed][outcome] for outcome in row])
            (kept if fixed == winner else discarded)[fixed] += contribution
    denom = 64**n
    Id = np.eye(4**n, dtype=np.int64)
    for j in (0, 1):
        assert np.array_equal(kept[j] + discarded[j], denom * Id)
    # Exact positive complement of the weighted sum. All summands in
    # 'discarded' are positive products, including for incompatible codes.
    assert np.array_equal(2 * denom * Id - sum(kept), sum(discarded))
    v = tensor([np.asarray([1, 0, 0, -1], dtype=np.int64)] * n)
    witness = F(int(v @ sum(kept) @ v), int(v @ v) * denom)
    assert witness == F(78081, 65536) and witness > 1 and witness / 2 < 1
    return {"histories": 5**n, "matrix_size": 4**n, "unweighted_moment": str(witness)}


def curves():
    comparisons = 0
    max_err = 0.0
    for j in (1, 2, 3, 4, 8):
        end = 4 if j == 8 else 9
        values = selection_moments(range(1, end + 1), j)
        for m, actual in values.items():
            err = abs(float(direct(m, j)) - actual)
            max_err = max(err, max_err)
            comparisons += 1
    assert max_err < 1e-12
    return {"small_count_vectors": comparisons, "maximum_absolute_error": max_err}


if __name__ == "__main__":
    print(curves())
    print(operators())
