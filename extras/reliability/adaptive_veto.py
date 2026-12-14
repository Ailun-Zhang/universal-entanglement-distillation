"""Exact Walsh moment certificates for one adaptive last check.

Run python -B adaptive_veto.py from this directory. The certificate
verifies the bounds without searching a syndrome or printing any list.
"""

import sys
from fractions import Fraction as F
from math import comb, factorial, isqrt
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "code"))
from contamination import display, floor_log2


def ball_transform(m, w, volume):
    """Return unnormalized Walsh coefficients by character weight."""
    out = [volume]
    for i in range(1, m + 1):
        v = sum((-1) ** j * comb(i - 1, j) * comb(m - i, w - j) for j in range(w + 1))
        out.append(v)
    assert sum(comb(m, i) * z * z for i, z in enumerate(out)) == (volume << m)
    assert sum(comb(m, i) * z for i, z in enumerate(out)) == (1 << m)
    return out


def certify(k):
    n, m, target = 1024, 1016, F(99, 100)
    den = 50**m
    dd = m - k - 1
    eps = F(1, n * n)
    count = [comb(m, w) for w in range(36)]
    word = [49 ** (m - w) for w in range(36)]
    mass = [c * q for c, q in zip(count, word)]
    vol = [sum(count[: i + 1]) for i in range(36)]
    cdf = [sum(mass[: i + 1]) for i in range(36)]
    if k == 807:
        accepted31, veto35, wmax = count[31], 0, 34
        lam, cap = F(1, 256), 9
        moment_tests = [(2, 55)]
    elif k == 809:
        accepted31, veto35, wmax = 9 * count[31] // 10, count[35] // 16, 35
        lam, cap = F(0), 91
        moment_tests = [(2, 51), (8, 216)]
    else:
        raise ValueError("fixed certificates at 807 and 809 only")
    L, M = vol[30] + accepted31, vol[34] + veto35
    pA = F(cdf[30] + accepted31 * word[31], den)
    pTail = F(den - cdf[34] - veto35 * word[35], den)
    assert 1 <= F(M, 1 << dd) < cap
    assert F(word[35], den) * M <= pTail
    T = ball_transform(m, wmax, vol[wmax])
    weights = [comb(m, i) for i in range(m + 1)]
    for j, bits in moment_tests:
        num = sum(a * x ** (2 * j) for a, x in zip(weights, T))
        assert (num << (2 * bits)) < (M ** (2 * j - 1) << m)
    if k == 807:
        zeta = F(3**cap, 1 << 55)
    else:
        zeta = sum(F(cap**r, factorial(r) << 51) for r in range(2, 8))
        zeta += F(3**cap, 1 << 216)
    first_cost = F(sum(mass[w] * vol[w] for w in range(32)), den << dd)
    G = pA - first_cost - zeta
    Hp = F(L, 1 << (dd + 1)) * pTail * (1 + zeta)
    sqrt_ratio = 1 + isqrt((M - 1) // L)
    Hinf = F(L, 1 << (dd + 1)) * (1 + sqrt_ratio * zeta) + F(L, 1 << m)
    mixed = (1 - lam) * Hp + lam * Hinf
    S = vol[30] + (target * den - cdf[30]) / word[31]
    upper = floor_log2((1 << m) / S)
    if lam:
        upper = min(upper, floor_log2(1 + eps * (1 << m) / (lam * S)))
        assert k == upper
    assert G > target and mixed < eps
    return (
        k,
        str(lam),
        upper,
        dd,
        wmax,
        display(F(M, 1 << dd), up=True),
        display(zeta, up=True),
        display(G),
        display(Hp, up=True),
        display(Hinf, up=True),
        display(mixed, up=True),
        display(eps, up=True),
    )


if __name__ == "__main__":
    import csv

    out = csv.writer(sys.stdout, lineterminator="\n")
    out.writerow(
        "achieved lambda upper prefix_checks max_shell "
        "occupancy_upper zeta_upper G_lower H_nominal_upper "
        "H_all_upper H_mixed_upper epsilon".split()
    )
    out.writerows(certify(k) for k in (807, 809))
