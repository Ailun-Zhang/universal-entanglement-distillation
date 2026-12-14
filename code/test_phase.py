"""Exact small-register tests of the stopping decoder and the rank formulas."""

from __future__ import annotations

from fractions import Fraction as F
from itertools import product
from math import comb

from delay import compare, rank
from phase import innovation_rank, minimax_row, uncalibrated


def symplectic(a, b):
    # A Pauli label consists of three X bits followed by three Z bits.
    return (((a >> 3) & b & 7) ^ ((b >> 3) & a & 7)).bit_count() & 1


def stopping():
    """Average over 1,890 ordered commuting check pairs, not independent hashes.

    n=3, risk 1/9. Candidate keys are phase labels, so the first 3 bits
    of every candidate are zero. Probabilities are integers in units of 1/64.
    All 64 possible true Pauli labels (including bit flips) are tested.
    """
    n, scale = 3, 64
    weights = {0: (52, 8, 4), 1: (58, 4, 2), 3: (61, 2, 1)}
    assert all(sum(row) == scale for row in weights.values())
    charge = sum((1 << y) * row[y] for row in weights.values() for y in (1, 2))
    eps = F(1, n * n)
    cost = F(charge, scale * (1 << n))
    assert cost <= eps
    checks = [
        (a, b) for a in range(1, 64) for b in range(1, 64) if a != b and symplectic(a, b) == 0
    ]
    assert len(checks) == 63 * 30
    words = list(weights)
    assignments = []
    for ys in product(range(3), repeat=len(words)):
        chosen = [(y, w) for w, y in zip(words, ys) if y]
        chosen.sort(key=lambda pair: (-pair[0], pair[1]))
        multiplicity = 1
        for w, y in zip(words, ys):
            multiplicity *= weights[w][y]
        assignments.append((chosen, multiplicity))
    full = len(checks) * scale ** len(words)
    mask = [[symplectic(a, b) for b in range(64)] for a in range(64)]
    false = [0] * 64
    good = [[0] * 3 for _ in range(64)]
    for a, b in checks:
        ma, mb = mask[a], mask[b]
        for x in range(64):
            for chosen, multiplicity in assignments:
                for y, w in chosen:
                    diff = x ^ w
                    if ma[diff] or (y == 1 and mb[diff]):
                        continue
                    if diff:
                        false[x] += multiplicity
                    else:
                        good[x][y] += multiplicity
                    break
    assert F(max(false), full) <= cost
    for x, row in weights.items():
        for y in (1, 2):
            assert F(good[x][y], full) >= (1 - cost) * F(row[y], scale)
    return {
        "true_labels": 64,
        "assignments": len(assignments),
        "ordered_checks": len(checks),
        "upper_bound": str(cost),
        "largest_wrong_match_probability": str(F(max(false), full)),
    }


def ordering():
    cases = 0
    for m in range(1, 14):
        strings = sorted(product("01", repeat=m), key=lambda s: (s.count("1"), s))
        for idx, e in enumerate(strings, 1):
            x = "10"
            for bit in e:
                x += str(int(x[-2]) ^ int(bit))
            assert innovation_rank(x, 2) == idx
        for p in (F(1, 50), F(1, 5), F(1, 3), F(49, 100)):
            for target in (F(1, 10), F(1, 2), F(99, 100), F(1)):
                left, found = target, F()
                for j in range(m + 1):
                    each = p**j * (1 - p) ** (m - j)
                    take = min(F(comb(m, j)), left / each)
                    found += take
                    left -= take * each
                    if not left:
                        break
                assert rank(m, p, target) == (j, found)
                cases += 1
    for n in range(2, 9):
        cost = F()
        for bits in product("01", repeat=n):
            a = uncalibrated("".join(bits))
            assert sum(a.values()) == 1 and min(a.values()) >= 0
            cost += sum((1 << y) * v for y, v in a.items() if y)
        assert cost <= F(1 << n, n * n)
    # Good and rare words for a genuine, large n. No enumeration here.
    for bits in ("0" * 1024, ("0000000011111111" * 64)):
        row = minimax_row(bits, 8, 9)
        assert sum(row.values()) == 1 and min(row.values()) >= 0
    assert max(minimax_row("0" * 1024, 8, 9)) == 790
    assert compare(1024)[4:8] == (784, 799, 15, 799)
    return {
        "ranks": cases,
        "enumerated_innovation_words": 2**14 - 2,
        "nested_table_sizes": "2 through 8",
    }


if __name__ == "__main__":
    print(ordering())
    print(stopping())
