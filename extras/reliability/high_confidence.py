"""All-input protection versus ordinary fixed-output fidelity.

Exact analytic certificate for N=1024, ell=8, p=1/50, alpha=1-N**(-2).
This success threshold is different from the 99 percent example.
No numerical optimization or search over protocols is used. All comparisons
are rational, including the outward rounding in the CSV output.
"""

from fractions import Fraction as F
from math import comb, factorial


def floorlog(x):
    a, b = x.numerator, x.denominator
    assert a > 0 and b > 0
    h = a.bit_length() - b.bit_length()
    return h - int((a << max(0, -h)) < (b << max(0, h)))


def decimal(x, up=False, digits=18):
    unit = 10**digits
    q, rem = divmod(x.numerator * unit, x.denominator)
    q += int(up and rem > 0)
    return f"{q // unit}.{q % unit:0{digits}d}"


def ball(m, w, i):
    """Walsh coefficient of a ball at a character of weight i."""
    if i == 0:
        return sum(comb(m, j) for j in range(w + 1))
    return sum((-1) ** j * comb(i - 1, j) * comb(m - i, w - j) for j in range(w + 1))


def dependence_certificate(m):
    # g=1 on weights <=45, 2/3 at weight 46, and zero otherwise.
    # z[i] is the unnormalized integer Walsh coefficient of 3g.
    z = [ball(m, 45, i) + 2 * ball(m, 46, i) for i in range(m + 1)]
    size = F(z[0], 3)
    assert size == sum(comb(m, w) for w in range(46)) + F(2, 3) * comb(m, 46)
    assert size < (415 << 257)
    weights = [comb(m, i) for i in range(m + 1)]
    assert sum(c * t for c, t in zip(weights, z)) == (3 << m)
    assert sum(c * t * t for c, t in zip(weights, z)) == (
        (9 * sum(comb(m, w) for w in range(46)) + 4 * comb(m, 46)) << m
    )
    for r, b in [(3, 70), (4, 130), (10, 379), (32, 689)]:
        num = sum(c * abs(t) ** r for c, t in zip(weights, z))
        den = 3 * z[0] ** (r - 1) * (1 << m)
        assert (num << b) < den
    # The normalized absolute Fourier moments decrease with r.
    zeta = F(415**2, 6 << 70)
    zeta += sum(F(415 ** (r - 1), factorial(r) << 130) for r in range(4, 10))
    zeta += sum(F(415 ** (r - 1), factorial(r) << 379) for r in range(10, 32))
    zeta += F(3**415, 415 << 689)  # exp(415)<3^415
    assert zeta < F(1, 10**11)
    return zeta


def certificate():
    m, n = 1016, 1024
    eps = F(1, n * n)
    alpha = 1 - eps
    base = 1 << 261
    L, J, bins = 3 * base // 4, 15, 1 << 257
    zeta = dependence_certificate(m)
    c = [comb(m, i) for i in range(47)]
    v = [sum(c[: i + 1]) for i in range(47)]
    q = [49 ** (m - i) for i in range(47)]
    mass = [a * b for a, b in zip(c, q)]
    cdf = [sum(mass[: i + 1]) for i in range(47)]
    den = 50**m
    assert v[44] < L < v[45] and cdf[44] < alpha * den < cdf[45]
    rank = v[44] + (alpha * den - cdf[44]) / q[45]
    uniform = rank / (1 << m)
    pA = F(cdf[44] + (L - v[44]) * q[45], den)
    pTail = 1 - F(cdf[45], den) - F(2 * mass[46], 3 * den)
    assert L == 12 * bins
    # Prefix collisions with earlier candidates. Monotone in the mean.
    low = sum(F(mass[i] * v[i] * bins, den * (J * bins - v[i]) ** 2) for i in range(45))
    # Overflow at the last shell from the affine-bin count variance.
    last = F(q[45] * L, den * 4 * (J - 12))
    G = pA - low - last - zeta
    assert G > alpha
    assert pTail * (F(3, 4) + zeta) + eps * (F(3, 4) + zeta + F(L, 1 << m)) < eps
    for j in [*range(21), None]:
        lam = F(1, 1 << j) if j is not None else F(0)
        k = 735 + j if j is not None else 755
        d = m - k - 4
        outside = F(L, 1 << (d + 4)) + zeta
        hp = pTail * outside
        worst = outside + F(L, 1 << m)
        risk = (1 - lam) * hp + lam * worst
        upper = floorlog(1 / uniform)
        if lam:
            upper = min(upper, floorlog(1 + eps / (lam * uniform)))
        assert k == upper and risk <= eps and d >= 257
        yield (
            str(lam),
            d,
            k,
            upper,
            decimal(G),
            decimal(hp, True),
            decimal(worst, True),
            decimal(risk, True),
            decimal(eps, True),
        )


if __name__ == "__main__":
    import csv
    import sys

    out = csv.writer(sys.stdout, lineterminator="\n")
    out.writerow(
        "lambda prefix_checks achieved upper nominal_G_lower "
        "nominal_H_upper all_H_upper mixed_H_upper epsilon".split()
    )
    out.writerows(certificate())
