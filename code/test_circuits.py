"""Actual gate-by-gate reception tests and optional stabilizer replay.

For a tableau check install Stim and use --stim. Alice and Bob are
simulated as two sets of N qubits. The classical controller sees only
authorized comparison bits, not the simulator's state. The final observable
queries test the execution, and supply no information to the protocol.
"""

from __future__ import annotations

import argparse
import json
from itertools import product
from pathlib import Path
from random import Random

import delivery
import rolling
import single
import streaming
from bit_code import R, T, decode, systematic
from device import Pairs
from online import Clock
from online import run as portfolio


def check_bch():
    H = systematic(499)
    assert sum(col.bit_count() for col in H) == 18172
    rng = Random(29313)
    tests = []
    for j in range(499):
        tests.append([j])
    for t in range(T + 1):
        tests.extend(rng.sample(range(499), t) for _ in range(20))
    for subset in tests:
        v = 0
        for j in subset:
            v ^= 1 << j if j < R else H[j - R]
        assert set(decode([(v >> j) & 1 for j in range(R)], 499)) == set(subset)
    return len(tests)


def check_search():
    # 2 means a slot already discarded in an earlier pass.
    nstates = 0
    for width in (1, 2, 4, 8):
        for word in product((0, 1, 2), repeat=width):
            dev = Pairs([j % 2 for j in word], [0] * width)
            for i, x in enumerate(word):
                if x == 2:
                    dev.discard(i)
            old = len(dev.active)
            odd = delivery.remove_odd(dev, list(range(width)))
            assert odd == word.count(1) % 2
            assert sum(dev.phase[i] for i in dev.active) <= word.count(1) - odd
            assert old - len(dev.active) <= 1 + odd * (width.bit_length() - 1)
            nstates += 1
    return nstates


def check_cancellations():
    q = 2
    trials = 0
    for x, z in product(range(2), repeat=2):
        mass = {}
        for P in range(1, 16):
            for Q in range(1, 16):
                if P == Q or rolling.sp(P, Q, q):
                    continue
                for w in range(16):
                    updated = w ^ (x * P) ^ ((z ^ rolling.sp(w, P, q)) * Q)
                    assert (updated == 0) == (w == ((x * P) ^ (z * Q)))
                    if updated == 0:
                        mass[w] = mass.get(w, 0) + 1
                    trials += 1
        if x or z:
            assert set(mass) == set(range(1, 16)) and len(set(mass.values())) == 1
        else:
            assert set(mass) == {0}
    return trials


def check_single():
    """Enumeration uses neither the hidden-state recurrence nor its transition table."""
    from fractions import Fraction as F
    from itertools import permutations

    n = 6

    def weights(bits, prob):
        a, b = prob.as_integer_ratio()
        return a ** sum(bits) * (b - a) ** (len(bits) - sum(bits))

    p = single.P
    xi = single.XI
    X = list(product((0, 1), repeat=n))
    cases = 0
    for d, h in permutations((1, 2, 3), 2):
        ends = list(single.triples(n, d, h))
        assert len({i for t in ends for i in [t, t - h, t - d]}) == 3 * len(ends)
        loss = 0
        denominator = 2**d * p.denominator ** (n - d) * xi.denominator**n
        for x in X:
            w = weights([x[t] ^ x[t - d] for t in range(d, n)], p)
            for flips in X:
                obs = [i ^ j for i, j in zip(x, flips)]
                md = sum(obs[t] ^ obs[t - d] for t in ends)
                mh = sum(obs[t] ^ obs[t - h] for t in ends)
                loss += w * weights(flips, xi) * int((mh, h) < (md, d))
                cases += 1
        actual = F(loss, denominator)
        delta = single.rival_error(h, n=n, d=d) - actual
        assert 0 <= delta < F(1, 10**7)
    # Every assignment of eight innovations and six reference flips.
    bins = [0] * 3
    for innovations in product((0, 1), repeat=8):
        for noise in X:
            accepted = wrong = 0
            for i in range(2):
                sign = 0
                observed = noise[3 * i]
                for j in range(2):
                    target = sign ^ innovations[4 * i + 2 * j]
                    sign = target ^ innovations[4 * i + 2 * j + 1]
                    next_observed = sign ^ noise[3 * i + j + 1]
                    if observed == next_observed:
                        accepted += 1
                        wrong += target != observed
                    observed = next_observed
            bins[max(0, accepted // 2 - wrong)] += weights(innovations, p) * weights(noise, xi)
            cases += 1
    dist = tuple(F(x, sum(bins)) for x in bins)
    assert single.clean_packets(2, 2, 2) == dist
    return cases


def check_seals(result):
    released = set()
    for line in result["instructions"]:
        op = line[0]
        if op == "seal":
            assert line[1] not in released
            released.add(line[1])
        if op in ("basis", "discard", "compare", "frame"):
            assert line[1] not in released
        if op == "bilateral":
            assert not released.intersection(line[1:3])
    assert set(result["output_slots"]) <= released


def program(name, tableau=False, seed=2503, save=False):
    opts = dict(seed=seed, tableau=tableau, readout=0.01, copies=9, save=save)
    if name == "register" or name == "remix":
        result = rolling.run(method="sparse" if name == "register" else "shuffle", **opts)
        if save:
            check_seals(result)
        assert result["peak_active"] <= 20 and result["peak_pending"] <= 32
    elif name == "single":
        result = single.execute(seed=seed, tableau=tableau, save=save)
        if save:
            check_seals(result)
        assert result["peak_active"] <= 22 and result["peak_pending"] <= 20
        assert result["readout_bits_per_node"] == result["measured_per_node"]
    elif name == "local32":
        result = streaming.run(**opts)
        assert result["live_buffer"] <= 32
    else:
        result = delivery.run(
            profile=name,
            phase_slip=0.01 * int(name == "phase"),
            replace=0.01 * int(name == "mixed"),
            **opts,
        )
    assert result["bad"] <= result["reported"]
    return result


def traces(tableau=False):
    """One fixed synthetic trace per design; never used as a bound."""
    for name in (*delivery.PROFILES, "local32", "register", "remix", "single"):
        row = program(name, save=True)
        if tableau:
            assert program(name, tableau=True, save=True) == row
        evidence = portfolio(
            Clock.default(1024), lambda arm, t, c: row["reported"], threshold=480
        )
        assert evidence == [(-1, row["reported"])]
        yield (
            name,
            2503,
            row["lag"],
            row["reported"],
            row["bad"],
            row["measured_per_node"],
            row["readout_bits_per_node"],
            row["two_qubit_per_node"],
        )


def verify(tableau=False):
    out = dict(bch=check_bch(), odd_subsets=check_search(), cancellations=check_cancellations())
    out["single_records"] = check_single()
    rows = list(traces(tableau))
    assert all(row[4] == 0 for row in rows)
    if tableau:
        # Include nontrivial faults, aborted packets and a second source seed.
        for seed in (1, 2):
            opts = dict(seed=seed, fault=0.0001, readout=0.01, copies=9, save=True)
            direct = rolling.run(**opts)
            assert rolling.run(tableau=True, **opts) == direct
            check_seals(direct)
        z = single.execute(seed=101, flag=single.FLAGS, save=True)
        assert z["flagged_packets"] > 0
        assert z == single.execute(seed=101, flag=single.FLAGS, save=True, tableau=True)
        check_seals(z)
    return {**out, "circuit_profiles": len(rows), "stim": tableau}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--stim", action="store_true", help="evolve all 2048 qubits with Stim")
    p.add_argument(
        "--trace", choices=[*delivery.PROFILES, "register", "remix", "local32", "single"]
    )
    p.add_argument("--seed", type=int, default=2503)
    p.add_argument("--out", type=Path)
    args = p.parse_args()
    if args.trace:
        z = program(args.trace, tableau=args.stim, seed=args.seed, save=True)
        if args.out:
            with args.out.open("x", encoding="utf8") as f:
                json.dump(z, f)
        print({k: v for k, v in z.items() if k not in ("instructions", "output_slots")})
    else:
        print(verify(args.stim))


if __name__ == "__main__":
    main()
