"""One destructive read per measured qubit in the 1024-pair experiment.

Each local projected bit is flipped independently with probability 1/100.
No nondemolition readout, repeated projection, or extra readout ancilla is
needed. All estimates and packet decisions are made on measured parities.
"""

from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import comb

import numpy as np
from certificates import rounded, tail
from pilots import scale_by
from rolling import run

N = 1024
D = 8
CAP = 12
PREFIX = 256
Q = 14
L = 48
S = 1
P = F(1, 50)
LOCAL = F(1, 100)
XI = 2 * LOCAL * (1 - LOCAL)
SCALE = 1 << 58
FLAGS = F(1, 10000)
LIMIT = 8


def triples(n, d, h):
    """Greedy disjoint triples for this comparison. Different comparisons
    may use the same pilot outcomes. They are charged by a union bound.
    """
    used = set()
    for t in range(max(d, h), n):
        batch = {t, t - d, t - h}
        if not used.intersection(batch):
            used.update(batch)
            yield t


def lag_estimate(signs):
    if len(signs) != PREFIX:
        raise ValueError("the pilot has 256 sites")
    losers = set()
    for d, h in combinations(range(1, CAP + 1), 2):
        margin = sum(
            (signs[t] ^ signs[t - h]) - (signs[t] ^ signs[t - d])
            for t in triples(len(signs), d, h)
        )
        losers.add(h if margin >= 0 else d)
    # A strict tournament winner, if present, is unique. Any choice is safe
    # if the comparison graph contains a cycle with no overall winner.
    return next((d for d in range(1, CAP + 1) if d not in losers), 1)


def execute(*, flag=F(0), **opts):
    return run(
        n=N,
        d=D,
        p=float(P),
        readout=float(LOCAL),
        copies=1,
        q=Q,
        L=L,
        limit=LIMIT,
        prefix=PREFIX,
        estimate=lag_estimate,
        radius=S,
        flagged=float(flag),
        **opts,
    )


def comparison_law(xi):
    """Conditional law of the difference of the two mismatch indicators.
    delta = true sign at t-d XOR true sign at t-h, bit = innovation at t.
    The three independent comparison flips come from disjoint local readings.
    """
    prob = {}
    for delta, bit in product((0, 1), repeat=2):
        z = [F(0)] * 3
        for a, b, c in product((0, 1), repeat=3):
            score = (bit ^ delta ^ b ^ c) - (bit ^ a ^ c)
            z[score + 1] += xi ** (a + b + c) * (1 - xi) ** (3 - a - b - c)
        assert sum(z) == 1
        prob[delta, bit] = z
    return prob


def rival_error(h, n=PREFIX, d=D, p=P, xi=XI):
    """Directed lower mass for winning a single comparison, then complement.

    A row stores the last H noiseless signs with the most recent bit at
    position zero. A column stores the score difference. Only disjoint
    triples enter, so their readout flips are independent given the signs.
    Every transition and distribution is rounded down in integer arithmetic.
    The total live mass never exceeds 2^58. Intermediate products are split
    at 32 bits by scale_by; both partial terms and their sum fit uint64.
    """
    H = max(d, h)
    assert h != d and 1 <= d <= H <= CAP and n >= H and 0 <= p <= 1 and 0 <= xi <= 1
    count = 1 << H
    X = np.arange(count)
    law = comparison_law(xi)

    def weight(prob):
        return int((1 << 32) * prob)

    acc = np.array([[weight(1 - p), weight(p)], [weight(1 - p), weight(p)]], dtype=np.uint64)
    kernel = np.array(
        [
            [[weight(x * (p if bit else 1 - p)) for x in law[delta, bit]] for bit in (0, 1)]
            for delta in (0, 1)
        ],
        dtype=np.uint64,
    )
    # The two possible predecessor rows of each destination.
    links = []
    for prev in (X >> 1, (X >> 1) + (count // 2)):
        birth = (X & 1) ^ ((prev >> (d - 1)) & 1)
        diff = ((prev >> (d - 1)) ^ (prev >> (h - 1))) & 1
        links.append((prev, acc[diff, birth, None], kernel[diff, birth]))
    init = [int(SCALE * p**w * (1 - p) ** (H - d - w) / (1 << d)) for w in range(H - d + 1)]
    q = np.array(
        [init[((j ^ (j >> d)) & ((1 << (H - d)) - 1)).bit_count()] for j in range(count)],
        dtype=np.uint64,
    )[:, None]
    observed = set(triples(n, d, h))
    for t in range(H, n):
        trial = t in observed
        width = q.shape[1]
        z = np.zeros((count, width + 2 * trial), dtype=np.uint64)
        for prev, base, updates in links:
            state = q[prev, :]
            if trial:
                for b in range(3):
                    z[:, b : b + width] += scale_by(state, updates[:, b, None])
            else:
                z += scale_by(state, base)
        q = z
    assert int(q.sum()) <= SCALE and q.shape[1] == 1 + 2 * len(observed)
    wins = int(q[:, len(observed) + int(h < d) :].sum())
    return 1 - F(wins, SCALE)


@lru_cache(None)
def pilot():
    return tuple(
        (h, len(tuple(triples(PREFIX, D, h))), rival_error(h))
        for h in range(1, CAP + 1)
        if h != D
    )


def local_weights(p, xi):
    """Return integer transition weights conditional on the previous reference flip.
    First index = old flip, second index = new flip. The three outcomes are
    rejection, correct acceptance and erroneous acceptance.
    """
    a, b = p.as_integer_ratio()
    c, e = xi.as_integer_ratio()
    table = [[[0] * 3 for m in range(2)] for n in range(2)]
    for i, j, x, y in product((0, 1), repeat=4):
        left = i ^ x
        right = j ^ y
        outcome = 0 if left != right else 1 + left
        table[i][j][outcome] += (c if j else e - c) * a ** (x + y) * (b - a) ** (2 - x - y)
    den = e * b * b
    assert all(sum(map(sum, row)) == den for row in table)
    return table, den


@lru_cache(None)
def clean_packets(cycles, lanes, L, p=P, xi=XI):
    """Exact lower count of clean packets from the counts (A,E).

    Each erroneous accepted target can spoil at most one packet. Conditional
    on A accepted targets and E erroneous ones, at least floor(A/L)-E
    packets are clean. Track rejections and E for each independent lane.
    Paths that can no longer include a clean packet contribute only to bin
    zero. Their total is recovered by normalization. Shared noisy references
    are handled by retaining the last readout flip as a two-state variable.
    """
    count = cycles * lanes
    if count < L:
        return (F(1),)
    c, e = xi.as_integer_ratio()
    table, den = local_weights(p, xi)
    max_k = count // L
    limit = count - L
    q = np.zeros((max_k, limit + 1), dtype=object)
    q[0, 0] = 1
    for _ in range(lanes):
        old = [q * (e - c), q * c]
        for _ in range(cycles):
            nxt = [np.zeros_like(q), np.zeros_like(q)]
            for i, j in product((0, 1), repeat=2):
                reject, good, bad = table[i][j]
                nxt[j][:, 1:] += old[i][:, :-1] * reject
                nxt[j] += old[i] * good
                nxt[j][1:, :] += old[i][:-1, :] * bad
            old = nxt
        q = old[0] + old[1]
    total = e**lanes * den**count
    bins = [0] * (max_k + 1)
    for errors in range(max_k):
        for reject in range(limit + 1):
            k = (count - reject) // L - errors
            if k > 0:
                bins[k] += q[errors, reject]
    bins[0] = total - sum(bins)
    assert min(bins) >= 0
    return tuple(F(x, total) for x in bins)


def certificate(flag=F(0), k=3):
    cycles = (N - PREFIX - D) // (2 * D)
    lanes = min(D, LIMIT)
    dist = clean_packets(cycles, lanes, L)
    lag_error = sum(v for _, _, v in pilot())
    cap = (N - PREFIX) // (2 * L)
    ball = sum(comb(2 * Q, s) for s in range(S + 1))
    risk = F(cap * ball, 4**Q - 1)
    gates = F(3 * Q * (L - 2 * Q) * 4**Q, 2 * (4**Q - 1)) + Q * Q + Q
    gates = -(-gates.numerator // gates.denominator)
    u = (1 - tail(2 * Q, S, XI)) * (1 - flag) ** (2 * gates)
    chance = sum(w * tail(b, k - 1, u) for b, w in enumerate(dist) if b >= k)
    lower = (1 - lag_error) * chance - risk
    assert risk <= F(1, N * N) and gates == 631 and cap == 8 and ball == 29
    return dict(
        flag=flag,
        lag_error=lag_error,
        targets=cycles * lanes,
        storage=Q + LIMIT,
        pending=L - 2 * Q,
        gates=gates,
        ball=ball,
        packets=cap,
        risk=risk,
        u=u,
        k=k,
        pairs=k * (L - 2 * Q),
        conditional=chance,
        G=lower,
    )


def tables(write):
    write(
        "single_pilot.csv",
        "rival disjoint_triples loss_upper",
        ((h, t, rounded(x, True, 14)) for h, t, x in pilot()),
    )
    rows = []
    for f, k in ((F(0), 3), (FLAGS, 2)):
        z = certificate(f, k)
        assert z["G"] >= F(99, 100)
        rows.append(
            (
                str(f),
                z["targets"],
                z["storage"],
                z["pending"],
                z["pairs"],
                z["gates"],
                rounded(z["lag_error"], True),
                rounded(z["risk"], True, 13),
                rounded(z["u"]),
                rounded(z["conditional"]),
                rounded(z["G"]),
            )
        )
    write(
        "single.csv",
        "flagged trials active pending target mean_gates_upper pilot_upper risk_upper pass_lower conditional_lower G_lower",
        rows,
    )


if __name__ == "__main__":
    tables(lambda name, fields, rows: print(name, fields, *rows, sep="\n"))
