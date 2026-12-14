"""Synthetic Pauli-column replay for the encoded logical interface.

This is not a physical encoding experiment. All operations are Clifford.
Each local fault is propagated on its actual two wires and one of the 529
columns, with no exchange across columns. The decoder is fed raw words and
syndromes, and never sees the true error label. Encoded Bell products are
represented by logical Pauli labels plus two independently propagated local
Pauli frames. No quantum trajectory is sampled to estimate the certificate.
"""

import sys
from collections import Counter
from functools import lru_cache
from math import prod
from pathlib import Path
from random import Random

BASE = Path(__file__).resolve().parent
sys.path.insert(0, str(BASE.parent))
from encoded_table import BUDGET, CODE
from golay_soft import (
    EVEN,
    LEADERS,
    MASK,
    NWORDS,
    ODD,
    channel,
    inner_masses,
    parity,
    read_error,
    syndrome,
)
from test_golay_soft import relevant_gates

sys.path.insert(0, str(CODE))
from blind_buffer import (
    Meter,
    N,
    Q,
    calibrate,
    close,
    collect,
    coordinates,
    extra,
    packets,
)


def classes(word):
    """A measured physical word or one inferred set of CSS error bits."""
    v = [(word >> (i * 23)) & MASK for i in range(23)]
    hs = tuple(syndrome(x) for x in v)
    label = sum(parity(x) << i for i, x in enumerate(v))
    return hs, syndrome(label), parity(label)


@lru_cache(maxsize=32)
def model(g, copies):
    theta = channel(g, copies=copies)
    return inner_masses(theta)[0]


def exact_binary(hs, outer, g, copies, cut=None):
    """Exact MAP parity, optional veto, plus the method of resolution.
    A sufficient bound on the mass of the bitwise mode resolves most cases.
    If needed, outward integer intervals are propagated through the
    likelihood products. Failure to separate triggers exact products."""
    weights = model(g, copies)
    classes0 = tuple(LEADERS[s].bit_count() for s in hs)
    nbits = 128
    scale = 1 << nbits
    lows = [tuple((v << nbits) // sum(row) for v in row) for row in weights]
    mode = sum(int(weights[u][1] > weights[u][0]) << i for i, u in enumerate(classes0))
    error = max(0, 23 * scale - sum(max(lows[u]) for u in classes0))
    if syndrome(mode) == outer and 2 * error < scale:
        if cut is None or error * (cut * cut + 1) <= scale:
            return parity(mode), False, "dominant"
    masks = [sum(1 << i for i, u in enumerate(classes0) if u == k) for k in range(4)]
    mult = Counter()
    for v in EVEN + ODD:
        w = v ^ LEADERS[outer]
        mult[parity(w), tuple((w & mask).bit_count() for mask in masks)] += 1

    def value(rows, add=0):
        factors = []
        for row, mask in zip(rows, masks):
            a, b = row[0] + add, row[1] + add
            n = mask.bit_count()
            factors.append([a ** (n - i) * b**i for i in range(n + 1)])
        out = [0, 0]
        for (bit, pattern), freq in mult.items():
            out[bit] += freq * prod(t[u] for t, u in zip(factors, pattern))
        return out

    lo = value(lows)
    hi = value(lows, 1)
    for bit in (0, 1):
        if lo[bit] > hi[1 - bit]:
            if cut is None or hi[1 - bit] * cut * cut <= lo[bit]:
                return bit, False, "interval"
            if lo[1 - bit] * cut * cut > hi[bit]:
                return bit, True, "interval"
    masses = value(weights)
    return (
        int(masses[1] > masses[0]),
        bool(cut and min(masses) * cut * cut > max(masses)),
        "full",
    )


def encoded_word(logical_bit, rng):
    outer = rng.choice(EVEN) ^ (MASK if logical_bit else 0)
    return sum(
        (rng.choice(EVEN) ^ (MASK if (outer >> i) & 1 else 0)) << (23 * i) for i in range(23)
    )


class Columns:
    """Ideal logical Bell trajectory with local physical Pauli faults."""

    def __init__(self, cap, d, seed, copies=9):
        self.cap, self.copies = cap, copies
        self.bound = BUDGET[cap]
        self.cut = {20: 5000, 22: 50, 32: 500}[cap] if copies == 1 else None
        self.rng = Random(seed + 139)
        self.signal = [0] * N
        src = Random(seed)
        for i in range(N):
            self.signal[i] = (
                src.getrandbits(1)
                if i < d
                else self.signal[i - d] ^ int(src.randrange(50) == 0)
            )
        self.label = {}
        self.local = {}
        self.events = []
        self.monitor = Counter()
        self.gates = 0
        self.high = 0
        self.released = 0
        self.wrong = 0
        self.veto = False
        self.ops = 0

    def arrive(self, i):
        if not self.label:
            self.events = []
            self.gates = 0
        self.label[i] = [0, self.signal[i]]
        self.local[i] = [[0, 0], [0, 0]]
        assert len(self.label) <= self.cap
        self.high = max(self.high, len(self.label))

    def correct(self, i, *, z):
        self.label[i][1] ^= z

    def discard(self, i):
        self.label.pop(i)
        self.local.pop(i)

    def basis(self, i, axis):
        self.events.append(("basis", i, axis))
        for f in [self.label[i], *self.local[i]]:
            if axis == "S":
                f[1] ^= f[0]
            elif axis == "H":
                f[0], f[1] = f[1], f[0]
            else:
                raise ValueError(axis)

    def cp(self, i, j, axis):
        if self.gates >= self.bound:
            self.veto = True
            return True
        self.gates += 1
        self.events.append(("couple", i, j, axis))

        def act(a, b):
            if axis & 1:
                a[1] ^= b[1]
            if axis & 2:
                a[1] ^= b[0]
            if axis & 1:
                b[0] ^= a[0]
            if axis & 2:
                b[1] ^= a[0]

        act(self.label[i], self.label[j])
        for side in range(2):
            a, b = self.local[i][side], self.local[j][side]
            act(a, b)
            self.ops += NWORDS
            for loc in range(NWORDS):
                if self.rng.randrange(10000) == 0:
                    self.monitor["physical_gate_faults"] += 1
                    e = self.rng.randrange(1, 16)
                    for bit, frame in enumerate((a, a, b, b)):
                        if (e >> bit) & 1:
                            frame[bit % 2] ^= 1 << loc
        return False

    def decision(self, mask, g, copies, veto):
        hs, t, bit = classes(mask)
        pred, fail, method = exact_binary(hs, t, g, copies, veto)
        self.monitor[method] += 1
        self.monitor["data_decisions" if g else "unexposed"] += 1
        self.monitor["max_cone"] = max(g, self.monitor["max_cone"])
        if fail:
            self.monitor["low_confidence"] += 1
            self.veto = True
        return bit ^ pred

    def measure(self, i, axis="X"):
        a, b = self.label[i]
        ideal = {"X": b, "Y": a ^ b, "Z": a}[axis]
        g = relevant_gates(self.events, i, axis)
        q = read_error(self.copies)
        rho = self.rng.getrandbits(1)
        value = 0
        for side, (x, z) in enumerate(self.local[i]):
            noise = {"X": z, "Y": x ^ z, "Z": x}[axis]
            true_bit = rho ^ (side * ideal)
            # Ideal encoded measurement of a logical Pauli returns one
            # uniformly distributed codeword in the associated coset.
            obs = encoded_word(true_bit, self.rng) ^ noise
            for k in range(NWORDS):
                if self.rng.randrange(q.denominator) < q.numerator:
                    obs ^= 1 << k
                    self.monitor["bad_readout_votes"] += 1
            y = self.decision(obs, g, self.copies, self.cut if g else None)
            self.monitor["incorrect_local_reads"] += int(y != true_bit)
            value ^= y
        self.discard(i)
        return value

    def release(self, ids):
        assert not self.veto
        for i in ids:
            lab = self.label[i][:]
            for idx, op in enumerate(("Z", "X")):
                g = relevant_gates(self.events, i, op)
                for side in range(2):
                    e = self.local[i][side][idx]
                    corrected = self.decision(e, g, 0, None)
                    self.monitor["logical_recovery_errors"] += corrected
                    lab[idx] ^= corrected
            self.wrong += int(any(lab))
            self.discard(i)
            self.released += 1


def replay(cap=22, d=8, seed=2503, copies=9):
    physical = Columns(cap, d, seed, copies)
    ctl = Meter(physical, cap)
    rng = Random(seed + 13)
    lag, ref = calibrate(ctl)
    delivered = []
    if lag:
        for _ in range(packets(cap)):
            live = collect(ctl, cap, lag, ref)
            test, data = coordinates(ctl, live, rng) if len(live) > Q else ([], [])
            ok, r = close(ctl, lag, ref, test)
            final = extra(ctl, data, r, rng) if ok else []
            ctl.veto |= physical.veto
            delivered.append(0 if ctl.veto else len(final))
            ctl.finish(final)
            physical.veto = False
            assert not physical.label and not physical.local
            ref = {i: ref[i] for i in range(ctl.offset - lag, ctl.offset)}
        assert ctl.offset == N
    assert physical.high == ctl.peak and sum(delivered) == physical.released
    return dict(
        cap=cap,
        copies=copies,
        truth=d,
        seed=seed,
        selected=lag,
        live=physical.high,
        physical_positions_per_side=physical.high * NWORDS,
        two_qubit_gates_both_sides=physical.ops,
        eligible=delivered,
        released=physical.released,
        wrong=physical.wrong,
        **dict(physical.monitor),
    )


if __name__ == "__main__":
    import argparse
    import json

    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--cap", type=int, default=22)
    cli.add_argument("--delay", type=int, default=8)
    cli.add_argument("--seed", type=int, default=2503)
    cli.add_argument("--copies", type=int, choices=(1, 9), default=9)
    cli.add_argument("--save", type=Path)
    args = cli.parse_args()
    data = replay(args.cap, args.delay, args.seed, args.copies)
    print(data, flush=True)
    if args.save:
        args.save.write_text(json.dumps(data, indent=2), encoding="utf8")
