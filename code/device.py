"""Bilateral Clifford instructions, two independent realizations.

Indices address received pairs. bit/phase are inaccessible to the receiver.
The fast simulation propagates Bell labels. With tableau=True, a separate
Stim stabilizer simulation evolves both laboratories explicitly and checks
the measured parities and every retained Bell stabilizer.
"""

from collections import Counter
from random import Random


class Pairs:
    def __init__(
        self, phase, bit, *, seed=1, tableau=False, readout=0.0, copies=1, fault=0.0, save=False
    ):
        self.n = n = len(phase)
        assert len(bit) == n and copies % 2 and 0 <= readout < 0.5
        self.phase = list(phase)
        self.bit = list(bit)
        self.active = set(range(n))
        self.readout = readout
        self.copies = copies
        self.fault = fault
        self.random = Random(seed)
        self.count = Counter()
        self.depth = [0] * n
        self.trace = [] if save else None
        self.sim = None
        self.measured = []
        if tableau:
            import stim

            self.sim = stim.TableauSimulator(seed=seed)
            self.sim.set_num_qubits(2 * n)
            for i in range(n):
                self.sim.h(i)
                self.sim.cx(i, n + i)
                if bit[i]:
                    self.sim.x(n + i)
                if phase[i]:
                    self.sim.z(n + i)

    def record(self, *row):
        if self.trace is not None:
            self.trace.append(row)

    def correct(self, i, x=0, z=0):
        """Apply X^x Z^z on Bob's side, or update his local Pauli frame."""
        assert i in self.active
        self.record("frame", i, int(x), int(z))
        self.bit[i] ^= int(x)
        self.phase[i] ^= int(z)
        if self.sim is not None:
            if x:
                self.sim.x(i + self.n)
            if z:
                self.sim.z(i + self.n)

    def cp(self, c, t, Q=1):
        """Controlled Pauli Q on Alice and its complex conjugate on Bob.
        Q=0,1,2,3 denotes I,X,Z,Y. CY* differs from CY by Z on control.
        """
        assert c != t and c in self.active and t in self.active
        if Q == 0:
            return
        self.record("bilateral", c, t, Q)
        self.count["two_qubit_per_node"] += 1
        self.depth[c] = self.depth[t] = 1 + max(self.depth[c], self.depth[t])
        u, v = Q & 1, Q >> 1
        self.phase[c] ^= (self.bit[t] & v) ^ (self.phase[t] & u)
        self.bit[t] ^= self.bit[c] & u
        self.phase[t] ^= self.bit[c] & v
        if self.sim is not None:
            gate = (None, self.sim.cx, self.sim.cz, self.sim.cy)[Q]
            gate(c, t)
            gate(c + self.n, t + self.n)
            if Q == 3:
                self.sim.z(c + self.n)
        if self.fault:
            # Independent local two-qubit depolarizing faults at both nodes.
            # A fault in Alice's register is the transpose Pauli on Bob.
            for _ in range(2):
                if self.random.random() < self.fault:
                    a = self.random.randrange(1, 16)
                    self.correct(c, a & 1, (a >> 1) & 1)
                    self.correct(t, (a >> 2) & 1, (a >> 3) & 1)
                    self.count["simulated_faults"] += 1

    def basis(self, i, gate):
        """Apply H or S on Alice and the complex conjugate on Bob."""
        assert i in self.active
        self.record("basis", i, gate)
        self.count["basis_changes_per_node"] += 1
        if gate == "H":
            self.phase[i], self.bit[i] = self.bit[i], self.phase[i]
            if self.sim is not None:
                self.sim.h(i, i + self.n)
        elif gate == "S":
            self.phase[i] ^= self.bit[i]
            if self.sim is not None:
                self.sim.s(i)
                self.sim.s_dag(i + self.n)
        else:
            raise ValueError("basis change must be H or S")

    def measure(self, i, axis="X"):
        """Return the disagreement of P and conjugate(P). Consume both halves."""
        assert i in self.active
        self.active.remove(i)
        self.count["measured_per_node"] += 1
        self.count["readout_bits_per_node"] += self.copies
        self.measured.append(i)
        parity = {"X": self.phase[i], "Y": self.phase[i] ^ self.bit[i], "Z": self.bit[i]}[axis]
        if self.sim is not None:
            s = self.sim
            if axis == "Y":
                s.s_dag(i)
                s.s(i + self.n)
            if axis != "Z":
                s.h(i, i + self.n)
            actual = int(s.measure(i) ^ s.measure(i + self.n))
            assert parity == actual, (axis, i, parity, actual)
        if self.readout:
            # Repeated, independent classical readout of each projective result.
            for _ in range(2):
                if (
                    sum(self.random.random() < self.readout for _ in range(self.copies))
                    > self.copies // 2
                ):
                    parity ^= 1
                    self.count["majority_errors"] += 1
        self.record("compare", i, axis, parity)
        return parity

    def discard(self, i):
        assert i in self.active
        self.record("discard", i)
        self.active.remove(i)

    def audit(self, indices):
        """Checker only. No information from this method is used by the policy."""
        if self.sim is not None:
            import stim

            for j in indices:
                for c, b in (("X", self.phase[j]), ("Z", self.bit[j])):
                    P = stim.PauliString(2 * self.n)
                    P[j] = P[j + self.n] = c
                    assert self.sim.peek_observable_expectation(P) == 1 - 2 * b
        return sum(int(self.phase[j] or self.bit[j]) for j in indices)


def delayed(n, d, flip, *, seed, phase_slip=0.0, replace=0.0, perfect=False):
    """Emit a delayed phase source with optional independent local faults.

    replace is the probability of replacing one pair by I/4 (Pauli twirl on
    Bob). phase_slip is the probability of an independent additional Z.
    """
    rng = Random(seed)
    x = [0] * n
    if not perfect:
        for i in range(n):
            x[i] = rng.randrange(2) if i < d else x[i - d] ^ int(rng.random() < flip)
    b = [0] * n
    for i in range(n):
        if rng.random() < replace:
            b[i] = rng.randrange(2)
            x[i] ^= rng.randrange(2)
        if rng.random() < phase_slip:
            x[i] ^= 1
    return x, b
