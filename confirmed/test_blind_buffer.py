"""True fixed-width stabilizer replay and exact local checks.

The fixed-slot backend allocates 2C qubits in all. It checks an output
state analytically before each irreversible release, without returning a
label to the policy. The right to use a slot returns only after the old
pair has been measured, discarded, or irrevocably delivered.
"""

import csv
from itertools import product
from pathlib import Path
from random import Random

from blind_buffer import (
    CAPS,
    D,
    N,
    Q,
    deadline,
    intervals,
    packets,
    receive,
    simulate,
    size,
)
from hard_buffer_bounds import gate_bound, split_weights


class SlotMachine:
    def __init__(self, cap, labels, seed, readout, copies, flagged):
        import stim

        self.stim = stim
        self.n = 0
        self.cap = cap
        self.s = stim.TableauSimulator(seed=seed)
        self.s.set_num_qubits(2 * cap)
        self.labels = iter(zip(*labels))
        self.r = Random(seed)
        self.f = Random(seed + 2)
        self.readout, self.copies, self.flagged = readout, copies, flagged
        self.free = list(range(cap))
        self.slot = {}
        self.out = []
        self.wrong = 0
        self.peak = 0

    def arrive(self, i):
        assert i == self.n and self.free
        self.n += 1
        a = self.free.pop()
        b = a + self.cap
        self.slot[i] = a
        self.s.reset(a, b)
        self.s.h(a)
        self.s.cx(a, b)
        z, x = next(self.labels)
        if x:
            self.s.x(b)
        if z:
            self.s.z(b)
        self.peak = max(self.peak, len(self.slot))
        assert self.s.num_qubits == 2 * self.cap

    def discard(self, i):
        self.free.append(self.slot.pop(i))

    def release(self, indices):
        assert set(indices) == set(self.slot)
        for i in indices:
            # Only diagnostic expectations, no measurement or control signal.
            a = self.slot[i]
            b = a + self.cap
            wrong = False
            for axis in ["X", "Z"]:
                p = self.stim.PauliString(2 * self.cap)
                p[a] = p[b] = axis
                res = self.s.peek_observable_expectation(p)
                assert res in (1, -1)
                wrong |= res == -1
            self.wrong += int(wrong)
            self.out.append(i)
            self.discard(i)

    def cp(self, i, j, p):
        a = self.slot[i]
        b = self.slot[j]
        op = [None, self.s.cx, self.s.cz, self.s.cy][p]
        op(a, b)
        op(a + self.cap, b + self.cap)
        if p == 3:
            self.s.z(a + self.cap)
        return self.f.random() < 1 - (1 - self.flagged) ** 2

    def basis(self, i, axis):
        a = self.slot[i]
        b = a + self.cap
        if axis == "H":
            self.s.h(a, b)
        elif axis == "S":
            self.s.s(a)
            self.s.s_dag(b)
        else:
            raise ValueError(axis)

    def correct(self, i, *, z):
        if z:
            self.s.z(self.slot[i] + self.cap)

    def measure(self, i, axis="X"):
        a = self.slot[i]
        b = a + self.cap
        if axis == "Y":
            self.s.s_dag(a)
            self.s.s(b)
        if axis != "Z":
            self.s.h(a, b)
        sign = int(self.s.measure(a) ^ self.s.measure(b))
        for _ in range(2):
            if (
                sum(self.r.random() < self.readout for _ in range(self.copies))
                > self.copies // 2
            ):
                sign ^= 1
        self.discard(i)
        return sign


def branch_test(cap, d, seed, flag, *, arbitrary=False):
    import sys
    from pathlib import Path

    sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "code"))
    from device import delayed

    raw = delayed(N, d, 0.02, seed=4 * seed)
    if arbitrary:
        rng = Random(252522 + seed)
        cut = deadline(cap, d)
        for i in range(cut, N):
            raw[0][i] = rng.getrandbits(1)
            raw[1][i] = rng.getrandbits(1)
    readout, copies = (0.01, 9) if not arbitrary else (0.15, 1)
    fast = simulate(
        cap,
        d,
        labels=raw,
        seed=seed,
        flagged=flag,
        readout=readout,
        copies=copies,
        save=True,
    )
    backend = SlotMachine(cap, raw, 4 * seed + 1, readout, copies, flag)
    controller, h = receive(backend, cap, seed=4 * seed + 2, save=True)
    assert fast["trace"] == controller.log
    assert fast["outputs"] == backend.out == controller.outputs
    assert fast["wrong"] == backend.wrong
    assert not controller.live and not backend.slot
    assert controller.peak == backend.peak <= cap
    assert fast["entanglers"] == controller.gates
    if h:
        assert controller.offset == N and len(controller.summary) == packets(cap)
        for i, (start, m, r, ok, veto, y, g) in enumerate(controller.summary):
            assert start == deadline(cap, h) + i * size(cap, h)
            assert g <= gate_bound(cap - 1, cap - 2 - Q, False)
            assert y == 0 or (not veto and ok and y == m - Q - r)
    return [
        cap,
        d,
        seed,
        flag,
        h,
        controller.peak,
        len(backend.out),
        backend.wrong,
        fast["flagged_packets"],
        controller.gates,
        controller.measured,
    ]


def intervals_test():
    checks = 0
    for c, d in product(CAPS, range(1, D + 1)):
        start = deadline(c, d)
        for _ in range(packets(c)):
            for count in (c - 1, Q):
                groups = intervals(start, count, d)
                span = count + len(groups)
                body = [i for word in groups for i in word[1:]]
                assert sorted(body) == list(range(start, start + span))
                assert set(range(start + span - d, start + span)) <= {z[-1] for z in groups}
                for group in groups:
                    e = len(group) - 1
                    for flipping in product((0, 1), repeat=e):
                        x = [0]
                        for bit in flipping:
                            x.append(x[-1] ^ bit)
                        a, b = 0, e
                        measured = {0, e}
                        while x[a] != x[b] and b - a > 1:
                            j = (a + b) // 2
                            measured.add(j)
                            if x[a] == x[j]:
                                a = j
                            else:
                                b = j
                        good = all(
                            x[i] == x[max(k for k in measured if k < i)]
                            for i in range(1, e)
                            if i not in measured
                        )
                        assert good == (sum(flipping) <= 1)
                        if sum(flipping) == 1:
                            assert len(group) - len(measured) == split_weights(
                                e, flipping.index(1) + 1
                            )
                        checks += 1
                start += span
        assert start == N
    return checks


def fractions_test():
    # Exhaustive syndrome counts on small widths. Use all nonzero
    # labels; partial slots and their signs are arbitrary.
    total = 0
    for m in range(2, 6):
        for n in range(1, m):
            k = m - n
            for r in range(k):
                for W in range(1, min(1 << r, 4**n) + 1):
                    # Number with a main match and nonzero residual.
                    for allowed_zero in (False, True):
                        match = set(range(int(not allowed_zero), W + int(not allowed_zero)))
                        if max(match) >= 4**n:
                            continue
                        count = sum(
                            int(x // 4**k in match and x % 4**k != 0) for x in range(1, 4**m)
                        )
                        assert count == W * (4**k - 1)
                        assert count * 4**n <= (1 << r) * (4**m - 1)
                        total += 1
    return total


def write(path, seed=2503):
    header = "cap truth seed flag_rate selected peak released wrong vetoed two_qubit_per_side measured_per_side"
    rows = []
    for c, d in product(CAPS, range(1, D + 1)):
        for flag in (0.0, 0.0001):
            rows.append(branch_test(c, d, seed, flag))
        print("paired fixed-width replays", c, d, flush=True)
    with Path(path).open("w", encoding="utf8", newline="") as fp:
        out = csv.writer(fp, lineterminator="\n")
        out.writerow(header.split())
        out.writerows(rows)
    for cap in CAPS:
        for seed in (1781, 7762):
            branch_test(cap, 8, seed, 0.0001, arbitrary=True)
    print(
        "joint traces",
        len(rows),
        "+ 6 nonmodel; interval tests",
        intervals_test(),
        "syndrome tests",
        fractions_test(),
    )


if __name__ == "__main__":
    import argparse

    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument(
        "--out", type=Path, default=Path(__file__).with_name("buffer_replays.csv")
    )
    write(args.parse_args().out)
