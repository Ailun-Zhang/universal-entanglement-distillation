"""Streaming Bell verifier with q stored pairs.

Outputs leave the processor after their last gate. They may be used only
once the packet's classical flag arrives. No measurement, correction or
quantum feedback on a released output is available to the processor.

A Pauli label has low q bits for X and upper q bits for Z. All changes of
basis are made on Alice's side and conjugated on Bob's. The randomization
uses only local Clifford gates, bilateral CNOTs and a shared classical seed.
"""

from __future__ import annotations

from fractions import Fraction as F
from math import comb
from random import Random

from certificates import tail
from delivery import PROFILES, Design, choose_lag
from device import Pairs, delayed
from pilots import pilot_bound


def sp(a, b, q):
    return ((((a >> q) & b) ^ ((b >> q) & a)) & ((1 << q) - 1)).bit_count() & 1


def rand_together(rng, q, anticommute):
    """Uniform ordered symplectic or isotropic 2-frame, as requested."""
    if not anticommute and q < 2:
        raise ValueError("two commuting directions require q>=2")
    P = rng.randrange(1, 1 << (2 * q))
    while True:
        Q = rng.randrange(1, 1 << (2 * q))
        if P != Q and sp(P, Q, q) == int(anticommute):
            return P, Q


def all_clifford(dev, pivots, rng):
    """Uniform symplectic action via recursive choice of the first hyperbolic pair.

    Select the preimages of X_1 and Z_1 uniformly among ordered anticommuting
    pairs. Reduce them to X_1 and Z_1 and recurse on their complement. This
    samples a uniform symplectic action without making a table of the group.
    """
    for offset in range(len(pivots)):
        block = pivots[offset:]
        n = len(block)
        x, z = rand_together(rng, n, True)

        def gate(i, g, j=None):
            nonlocal x, z
            if g == "CX":
                dev.cp(block[i], block[j])
            else:
                dev.basis(block[i], g)

            def image(u):
                b = (u >> i) & 1
                p = (u >> (n + i)) & 1
                if g == "CX":
                    return u ^ (b << j) ^ (((u >> (n + j)) & 1) << (n + i))
                if g == "H":
                    return u ^ ((p ^ b) << i) ^ ((p ^ b) << (n + i))
                return u ^ (b << (n + i))

            x, z = image(x), image(z)

        for i in range(n):
            if (x >> (i + n)) & 1:
                gate(i, "S" if (x >> i) & 1 else "H")
        if not x & 1:
            j = (x & -x).bit_length() - 1
            gate(j, "CX", 0)
        for i in range(1, n):
            if (x >> i) & 1:
                gate(0, "CX", i)
        assert x == 1 and (z >> n) & 1
        for i in range(1, n):
            if (z >> i) & 1:
                if (z >> (n + i)) & 1:
                    gate(i, "S")
                gate(i, "H")
            if (z >> (n + i)) & 1:
                gate(i, "CX", 0)
        if z & 1:
            gate(0, "H")
            gate(0, "S")
            gate(0, "H")
        assert x == 1 and z == 1 << n


def inject(dev, pivots, t, rng, method="sparse"):
    """Couple one arriving pair, then relinquish it permanently."""
    q = len(pivots)
    if method == "shuffle":
        all_clifford(dev, pivots, rng)
        dev.cp(t, pivots[0])
        dev.cp(pivots[1], t)
    elif method == "sparse":
        P, Q = rand_together(rng, q, False)
        for v in (P, Q):
            for i, r in enumerate(pivots):
                axis = ((v >> i) & 1) + 2 * ((v >> (i + q)) & 1)
                if axis:
                    dev.cp(t, r, axis)
            dev.basis(t, "H")
    else:
        raise ValueError(method)


class Packet:
    def __init__(self, dev, q, L, rng, method="sparse", flagged=0.0, flags_seed=1, radius=0):
        assert q >= 2 and L > 2 * q
        self.dev, self.q, self.L, self.rng, self.method = dev, q, L, rng, method
        self.radius = radius
        self.misses = 0
        self.flag_rate = flagged
        self.stop_after_flag = False
        self.stopped = False
        self.flags_rng = Random(flags_seed)
        self.baseline = dev.count["two_qubit_per_node"]
        self.pos = 0
        self.held = []
        self.pending = []
        self.released = []
        self.good = True
        self.flags = []
        self.max_held = 0
        self.max_pending = 0

    def take(self, t):
        """Input one eligible pair, without accessing any future systems."""
        v, q = self.dev, self.q
        if self.pos < q:
            self.held.append(t)
        elif self.pos < self.L - q:
            inject(v, self.held, t, self.rng, self.method)
            self.pending.append(t)
            v.record("seal", t)
            if self.pos == self.L - q - 1:
                all_clifford(v, self.held, self.rng)
        else:
            memory = self.held.pop()
            v.cp(memory, t)
            phase = v.measure(memory, "X")
            bit = v.measure(t, "Z")
            self.misses += phase + bit
            self.good = self.misses <= self.radius
        self.pos += 1
        self.max_held = max(self.max_held, len(self.held))
        self.max_pending = max(self.max_pending, len(self.pending))
        if self.pos == self.L:
            # A heralded fault discards this packet. No action is taken on the
            # already sealed targets. Faults do not leak across packet boundaries.
            gates = v.count["two_qubit_per_node"] - self.baseline
            self.baseline += gates
            if self.flag_rate and self.flags_rng.random() < 1 - (1 - self.flag_rate) ** (
                2 * gates
            ):
                self.good = False
                v.count["flagged_packets"] += 1
                if self.stop_after_flag:
                    self.stopped = True
            # A preparation group may feed two consecutive packets.
            # Refuse all future releases in this frame after a group flag.
            if self.stopped:
                self.good = False
            self.flags.append(self.good)
            v.record("flag", int(self.good))
            if self.good:
                self.released.extend(self.pending)
            self.pos = 0
            self.misses = 0
            self.held = []
            self.pending = []
            self.good = True

    def close(self):
        # Partial packet can never be released. Its systems are ignored.
        if self.pos:
            self.dev.record("flag", 0)
        return self.released


PREFIX = 176
LENGTH = 56
QUBITS = 12


def layout(n, d, prefix=PREFIX, limit=8):
    """The available lanes are the first min(limit,d) residue chains."""
    cycles = max(0, (n - prefix - d) // (2 * d))
    return cycles, min(d, limit)


def protocol(
    dev,
    seed,
    method="sparse",
    prefix=PREFIX,
    L=LENGTH,
    q=QUBITS,
    limit=8,
    flagged=0.0,
    estimate=None,
    radius=0,
):
    """A prefix is read directly. Each subsequent target waits one lag.

    The cap of eight target memories is part of the hardware design; all
    delays 1,...,12 are compared. Unused lanes are skipped, never retimed.
    """
    n = dev.n
    if n != 1024 or not 14 <= prefix <= n - 12 or not 0 <= radius <= 2 * q:
        raise ValueError("this reference schedule uses N=1024")
    ball = sum(comb(2 * q, r) for r in range(radius + 1))
    if ((n - prefix) // (2 * L)) * n * n * ball > 4**q - 1:
        raise ValueError("increase the verifier width")
    signs = [dev.measure(i) for i in range(prefix)]
    d = choose_lag([signs], PROFILES["short"]) if estimate is None else estimate(signs)
    assert 1 <= d <= 12
    cycles, lanes = layout(n, d, prefix, limit)
    packet = Packet(
        dev, q, L, Random(seed), method, flagged=flagged, flags_seed=seed + 1, radius=radius
    )
    left = [dev.measure(prefix + i) for i in range(lanes)]
    accepts = 0
    peak = 0
    for z in range(cycles):
        start = prefix + (2 * z + 1) * d
        # Up to 'lanes' targets wait for the next reference measurements.
        peak = max(peak, len(packet.held) + lanes)
        right = [dev.measure(start + d + i) for i in range(lanes)]
        for i in range(lanes):
            target = start + i
            if left[i] == right[i]:
                accepts += 1
                dev.correct(target, z=left[i])
                packet.take(target)
            else:
                dev.discard(target)
            peak = max(peak, len(packet.held) + lanes - 1 - i)
        left = right
    out = packet.close()
    assert peak <= q + lanes
    return out, dict(
        lag=d,
        eligible=accepts,
        peak_active=peak,
        peak_pending=packet.max_pending,
        flags=list(map(int, packet.flags)),
    )


def run(
    n=1024,
    d=8,
    p=0.02,
    *,
    seed=2503,
    method="sparse",
    tableau=False,
    readout=0.0,
    copies=1,
    fault=0.0,
    save=False,
    **kwargs,
):
    phase, bit = delayed(n, d, p, seed=4 * seed)
    dev = Pairs(
        phase,
        bit,
        seed=4 * seed + 1,
        tableau=tableau,
        readout=readout,
        copies=copies,
        fault=fault,
        save=save,
    )
    live, out = protocol(dev, 4 * seed + 2, method=method, **kwargs)
    out.update(reported=len(live), bad=dev.audit(live), **dict(dev.count))
    if save:
        out.update(instructions=dev.trace, output_slots=live)
    return out


def packet_success(count, k, *, p=F(1, 50), L=LENGTH, usable=F(1)):
    """Mass of at least k completely clean packets.

    At the true lag, two independent innovations govern each target. Mixed
    outcomes are rejected, two reversals create a kept phase error.
    """
    a, b = p.as_integer_ratio()
    accepted = (b - a) ** 2 + a * a
    rejected = 2 * a * (b - a)
    multiplicity = [0] * (1 + count // L)
    for r in range(count + 1):
        multiplicity[r // L] += comb(count, r) * accepted**r * rejected ** (count - r)
    assert sum(multiplicity) == b ** (2 * count)
    clean = F((b - a) ** 2, accepted) ** L * usable
    return sum(
        F(weight, b ** (2 * count)) * tail(packets, k - 1, clean)
        for packets, weight in enumerate(multiplicity)
        if packets >= k
    )


def guarantee(
    *, d=8, n=1024, p=F(1, 50), prefix=PREFIX, q=QUBITS, L=LENGTH, limit=8, k=5, flagged=F(0)
):
    control = Design(1, prefix, (), common=True)
    learn = pilot_bound(d, n, control, p=p)
    vote = 2 * n * tail(9, 4, F(1, 100))
    cycles, lanes = layout(n, d, prefix, limit)
    attempts = cycles * lanes
    eps = F((n - prefix) // (2 * L), 4**q - 1)
    assert eps <= F(1, n * n)
    # On a clean packet Jensen gives E[(1-f)^(2G)] >=
    # (1-f)^(2 E G), with G the number of entanglers per laboratory.
    from math import ceil

    mean_bound = ceil(F(3 * q * (L - 2 * q) * 4**q, 2 * (4**q - 1)) + q * q + q)
    usable = (1 - flagged) ** (2 * mean_bound)
    ok = packet_success(attempts, k, p=p, L=L, usable=usable)
    # The pilot and later innovations are independent at the true lag.
    return dict(
        attempts=attempts,
        active=q + limit,
        pending=L - 2 * q,
        pairs=k * (L - 2 * q),
        mean_bound=mean_bound,
        charge=eps,
        pilot=learn,
        noise=vote,
        tail=ok,
        success=(1 - learn) * ok - vote - eps,
    )
