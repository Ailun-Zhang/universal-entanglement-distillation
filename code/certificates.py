"""Certified finite yields for the data-dependent parity circuits."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import comb

from bit_code import R, T
from delivery import PROFILES, split
from pilots import P, pilot_bound, short_bound


def tail(n, k, p):
    a, b = p.as_integer_ratio()
    return 1 - F(
        sum(comb(n, i) * a**i * (b - a) ** (n - i) for i in range(min(n, k) + 1)), b**n
    )


def runs(indices, d):
    """Lengths of the directed segments rooted at measured signs."""
    S = set(indices)
    ans = Counter()
    for i in indices:
        if i - d in S:
            continue
        j = i
        while j in S:
            j += d
        ans[(j - i) // d] += 1
    assert sum(k * v for k, v in ans.items()) == len(indices)
    return ans


def errors(segments, q, p, limit):
    """Transfer polynomial for e_i XOR f_i XOR f_(i-d).

    Each segment starts immediately after a measured sign. A phase slip at
    an interior site affects both incident differences. No independent-error
    approximation is made for these correlated residuals.
    """
    a, b = p.as_integer_ratio()
    c, e = q.as_integer_ratio()
    out = [1] + [0] * limit
    den = 1
    for length, mult in segments.items():
        u = [e - c] + [0] * limit
        v = [c] + [0] * limit
        for _ in range(length):
            same = [(b - a) * x + a * y for x, y in zip(u, v)]
            opp = [a * x + (b - a) * y for x, y in zip(u, v)]
            u = [(e - c) * (x + y) for x, y in zip(same, [0] + opp)]
            v = [c * (x + y) for x, y in zip(opp, [0] + same)]
        w = [x + y for x, y in zip(u, v)]
        tot = e * (b * e) ** length
        for _ in range(mult):
            out = [sum(out[k - j] * w[j] for j in range(k + 1)) for k in range(limit + 1)]
            den *= tot
    assert sum(out) <= den
    return [F(x, den) for x in out]


def helper_budget(tries, n, q, p=P):
    """Independent 5-site groups. No assumption on bit/phase independence
    at a site is needed: the tail counts *all* potentially used odd slots.
    """
    uniform = [F(), F()]
    for f in product((0, 1), repeat=5):
        weight = q ** sum(f) * (1 - q) ** (5 - sum(f))
        changes = sum(x != y for x, y in zip(f, f[1:]))
        for parity in (0, 1):
            w = changes if not parity else 4 - changes
            uniform[parity] += weight * (1 - p) ** (4 - w) * p**w
    keep = sum(uniform)
    return (1 - tail(tries, R - 1, keep), R * uniform[1] / keep, tail(n + 2 * tries, T, q))


@lru_cache(None)
def transition(n, s, limit):
    """Distribute w marked slots without replacement; remove one per odd group."""
    b = 1 << s
    counts = {(0, 0): 1}
    for start in range(0, n, b):
        a = min(n - start, b)
        choices = [comb(a, i) for i in range(min(a, limit) + 1)]
        tmp = defaultdict(int)
        for (w, r), mass in counts.items():
            for i in range(min(limit - w, a) + 1):
                tmp[w + i, r + i % 2] += choices[i] * mass
        counts = tmp
    rows = []
    for w in range(limit + 1):
        denom = comb(n, w)
        vals = [
            (w - r, F(counts[w, r], denom))
            for r in range(w % 2, w + 1, 2)
            if counts.get((w, r), 0)
        ]
        assert sum(q for _, q in vals) == 1
        rows.append(vals)
    return rows


@lru_cache(None)
def occupancy(n, scales, limit, prob, checks=20, bits=72):
    """Lower mass by guaranteed yield, discarding paths not proved clean.

    An error in a spent pivot is removed at most once. For nondecreasing
    powers the burden is bounded above by the charge on the dominating chain
    (summation by parts). Every intermediate probability rounds downward.
    """
    assert tuple(scales) == tuple(sorted(scales))
    den = 1 << bits
    live = {(w, 0): int(den * mass) for w, mass in enumerate(prob)}
    costs = checks
    for s in scales:
        rows = transition(n, s, limit)
        costs += (n + (1 << s) - 1) >> s
        nxt = defaultdict(int)
        for (w, c), cnt in live.items():
            for after, pr in rows[w]:
                mass = pr.numerator * cnt // pr.denominator
                if mass:
                    nxt[after, c + (w - after) * s] += mass
        live = nxt
    points = defaultdict(int)
    for (w, c), x in live.items():
        if w == 0:
            points[max(0, n - costs - c)] += x
    assert sum(points.values()) <= den
    return {k: F(v, den) for k, v in points.items()}


def certificate(name, d, *, n=1024, p=P, q=None, limit=None, readout=F(1, 100), repeats=9):
    """Evaluate, never train, a prespecified profile on the stated source."""
    spec = PROFILES[name]
    target = {"blind": 650, "short": 685, "phase": 500, "mixed": 200}[name]
    if q is None:
        q = {"phase": F(1, 100), "mixed": F(1, 200)}.get(name, F())
    if limit is None:
        limit = {"blind": 48, "short": 48, "phase": 80, "mixed": 50}[name]
    remaining, groups = split(n, d, spec)
    k = len(remaining)
    helper_cost = helper_budget(len(groups), k, q, p) if groups else (F(), F(), F())
    if name in ("blind", "short"):
        if q:
            raise ValueError("the ideal-input certificate assumes no extra raw phase slips")
        lag = pilot_bound(d, n, spec, p)
    else:
        lag = short_bound(q, n, d, p)
    if q:
        prob = errors(runs(remaining, d), q, p, limit)
    else:
        prob = [F(comb(k, w)) * p**w * (1 - p) ** (k - w) for w in range(limit + 1)]
    checks = (n * n - 1).bit_length()
    success = occupancy(k, spec.powers, limit, tuple(prob), checks)
    vote = 2 * n * tail(repeats, repeats // 2, readout)
    lower = sum(v for y, v in success.items() if y >= target)
    assert 0 <= lower <= 1
    failure = [lag, 1 - lower, *helper_cost, vote]
    guarantee = 1 - sum(failure)
    return (name, d, k, target, *failure, guarantee)


def rounded(x, up=False, k=11):
    m = 10**k
    v, r = divmod(x.numerator * m, x.denominator)
    v += int(bool(r) and up)
    return f"{v // m}.{v % m:0{k}d}"


def delivery_table():
    for name in PROFILES:
        for d in range(1, 13) if name == "blind" else (8,):
            row = certificate(name, d)
            assert row[-1] >= F(99, 100), (name, d, float(row[-1]))
            yield (*row[:4], *(rounded(f, True) for f in row[4:-1]), rounded(row[-1]))


if __name__ == "__main__":
    for row in delivery_table():
        print(*row, flush=True)
