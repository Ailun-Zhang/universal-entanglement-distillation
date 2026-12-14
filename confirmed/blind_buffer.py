"""All-lag receiver with a hard pre-release cap, including the input port.

All positions, including immediately measured arrivals, count toward C.
No candidate leaves the apparatus before the irrevocable release decision.
The receiver uses neither the flip rate nor the hidden lag. Logical gates
are ideal on unflagged packets. The controller never reads error labels.

For a synthetic replay put device.py from the accompanying distillation
code on PYTHONPATH. Its Bell/stabilizer simulator is used only by simulate().
The controller itself uses only the Python standard library.
"""

from itertools import combinations
from math import prod
from random import Random

N = 1024
D = Q = 12
CAPS = (20, 22, 32)


def pieces(m, lag):
    return max(lag, (m + 2) // 3)


def size(cap, lag):
    return cap - 1 + Q + pieces(cap - 1, lag) + pieces(Q, lag)


def packets(cap):
    if cap not in CAPS:
        raise ValueError("certified total caps are 20, 22, 32")
    return min(16, (N - D * D) // (cap - 1 + 3 * D))


def deadline(cap, lag):
    return N - packets(cap) * size(cap, lag)


def intervals(start, count, lag):
    """Open-left, closed-right intervals in each of the lag residue chains.

    A block contains count targets and g measured reference positions. Divide
    its slots and its g intervals separately among the residue chains in
    cyclic order. Within a chain use balanced lengths, longer ones first.
    The last lag slots always are references for the following block.
    """
    g = pieces(count, lag)
    out = []
    for i in range(lag):
        slots = (count + g + lag - 1 - i) // lag
        groups = (g + lag - 1 - i) // lag
        low = start + i - lag
        for j in range(groups):
            edges = (slots + groups - 1 - j) // groups
            assert edges >= 1
            out.append(tuple(range(low, low + (edges + 1) * lag, lag)))
            low += edges * lag
    assert sum(len(z) - 2 for z in out) == count and len(out) == g
    return tuple(out)


class Meter:
    """Permit operations only on arrived, unreleased positions.

    Backend calls measure(index,axis) return one noisy parity bit. A
    truthy return value from cp denotes a local gate flag at either node.
    Any such flag rules out release of the entire current packet.
    """

    def __init__(self, backend, cap, save=False):
        self.backend, self.cap = backend, cap
        self.offset = 0
        self.live = set()
        self.peak = self.gates = self.measured = 0
        self.veto = False
        self.log = [] if save else None
        self.outputs = []
        self.summary = []

    def rec(self, *entry):
        if self.log is not None:
            self.log.append(entry)

    def arrive(self):
        i = self.offset
        self.offset += 1
        assert i < N and len(self.live) < self.cap
        self.live.add(i)
        if hasattr(self.backend, "arrive"):
            self.backend.arrive(i)
        self.peak = max(self.peak, len(self.live))
        self.rec("arrive", i)
        return i

    def measure(self, i, axis="X"):
        assert i in self.live
        value = int(self.backend.measure(i, axis))
        self.live.remove(i)
        self.measured += 1
        self.rec("read", i, axis, value)
        return value

    def cp(self, i, j, pauli=1):
        assert i in self.live and j in self.live and i != j
        if pauli:
            flagged = bool(self.backend.cp(i, j, pauli))
            self.veto |= flagged
            self.gates += 1
            self.rec("couple", i, j, pauli, int(flagged))

    def single(self, i, axis):
        assert i in self.live
        self.backend.basis(i, axis)
        self.rec("basis", i, axis)

    def sign(self, i, error):
        assert i in self.live
        if error:
            self.backend.correct(i, z=1)
            self.rec("phase", i)

    def discard(self, i):
        assert i in self.live
        self.backend.discard(i)
        self.live.remove(i)
        self.rec("discard", i)

    def finish(self, slots):
        if self.veto:
            slots = ()
        if slots:
            assert self.live == set(slots)
            self.rec("release", tuple(slots))
            self.outputs.extend(slots)
            if hasattr(self.backend, "release"):
                self.backend.release(tuple(slots))
            self.live.clear()
        else:
            for i in sorted(self.live):
                self.discard(i)
        self.veto = False


def calibrate(meter):
    """Each two-candidate contest takes place at the earlier deadline."""
    times = {h: deadline(meter.cap, h) for h in range(1, D + 1)}
    lost = set()
    signs = []
    errors = [0] * (D + 1)
    for end in sorted(set(times.values())):
        while len(signs) < end:
            x = meter.measure(meter.arrive())
            for h in range(1, D + 1):
                if h <= len(signs):
                    errors[h] += signs[-h] ^ x
            signs.append(x)
        for h, j in combinations(times, 2):
            if min(times[h], times[j]) == end:
                lost.add(j if h + 4 * errors[h] <= j + 4 * errors[j] else h)
        for h in times:
            if times[h] == end and h not in lost:
                return h, {i: signs[i] for i in range(end - h, end)}
    return None, {}


def collect(meter, cap, lag, ref):
    """Split unequal-sign intervals at measured midpoints."""
    groups = intervals(meter.offset, cap - 1, lag)
    anchors = {z[-1] for z in groups}
    for _ in range(cap - 1 + len(groups)):
        pos = meter.arrive()
        if pos in anchors:
            ref[pos] = meter.measure(pos)
    retained = []
    for z in groups:
        l, r = 0, len(z) - 1
        while r - l > 1 and ref[z[l]] != ref[z[r]]:
            j = (l + r) // 2
            ref[z[j]] = meter.measure(z[j])
            if ref[z[l]] == ref[z[j]]:
                l = j
            else:
                r = j
        prev = ref[z[0]]
        for pos in z[1:-1]:
            if pos in ref:
                prev = ref[pos]
            else:
                meter.sign(pos, prev)
                retained.append(pos)
    assert meter.live == set(retained)
    return retained


def symp(p, t, n):
    return ((((p >> n) & t) ^ ((t >> n) & p)) & ((1 << n) - 1)).bit_count() & 1


def hyperbolic_pair(n, rng):
    """Exactly uniform nonzero P, then a uniform partner of inner product 1."""
    p = rng.randrange(1, 1 << (2 * n))
    # Complete one unknown bit of the partner using the affine constraint.
    j = ((p & -p).bit_length() - 1 + n) % (2 * n)
    v = rng.randrange(1 << (2 * n - 1))
    t = (v & ((1 << j) - 1)) | ((v >> j) << (j + 1))
    t |= (1 ^ symp(p, t, n)) << j
    return p, t


def coordinates(meter, retained, rng, q=Q):
    """Sample q output coordinates of a uniform binary symplectic action.

    Row reduction follows the random-basis construction of rolling.py.
    We keep each chosen pivot in place and neither swap wires nor complete
    the unused symplectic basis. The control flow uses public choices only.
    """
    slots = list(retained)
    checked = []
    for _ in range(q):
        n = len(slots)
        p, t = hyperbolic_pair(n, rng)

        def gate(i, axis, j=None):
            nonlocal p, t
            if axis == "CX":
                meter.cp(slots[i], slots[j])
            else:
                meter.single(slots[i], axis)

            def image(v):
                x, z = (v >> i) & 1, (v >> (i + n)) & 1
                if axis == "CX":
                    return v ^ (x << j) ^ (((v >> (j + n)) & 1) << (i + n))
                if axis == "S":
                    return v ^ (x << (i + n))
                return v ^ ((x ^ z) << i) ^ ((x ^ z) << (i + n))

            p, t = image(p), image(t)

        for j in range(n):
            if (p >> (j + n)) & 1:
                gate(j, "S" if (p >> j) & 1 else "H")
        pivot = (p & -p).bit_length() - 1
        for j in range(n):
            if j != pivot and (p >> j) & 1:
                gate(pivot, "CX", j)
        for j in range(n):
            if j == pivot:
                continue
            if (t >> j) & 1:
                if (t >> (j + n)) & 1:
                    gate(j, "S")
                gate(j, "H")
            if (t >> (j + n)) & 1:
                gate(j, "CX", pivot)
        if (t >> pivot) & 1:
            for axis in ("H", "S", "H"):
                gate(pivot, axis)
        assert p == 1 << pivot and t == 1 << (pivot + n)
        checked.append(slots.pop(pivot))
    return checked, slots


def close(meter, lag, ref, checked):
    """Compare each arriving closing pair *immediately*, before any later
    references are available. Only the classical record waits for anchors.
    """
    groups = intervals(meter.offset, Q, lag)
    anchors = {z[-1] for z in groups}
    results = {}
    zero_bits = True
    used = 0
    for _ in range(Q + len(groups)):
        pos = meter.arrive()
        if pos in anchors:
            ref[pos] = meter.measure(pos)
        elif not checked:
            meter.discard(pos)
        else:
            pivot = checked[used]
            used += 1
            meter.cp(pivot, pos)
            results[pos] = meter.measure(pivot)
            zero_bits &= meter.measure(pos, "Z") == 0
    if not checked:
        return False, 0
    assert used == Q
    words = prod(len(z) - 1 for z in groups if ref[z[0]] != ref[z[-1]])
    valid = bool(zero_bits)
    for z in groups:
        path = [ref[z[0]], *(results[i] for i in z[1:-1]), ref[z[-1]]]
        valid &= sum(a ^ b for a, b in zip(path, path[1:])) <= 1
    return valid, (words - 1).bit_length()


def extra(meter, slots, r, rng):
    """Each supplemental random sign test consumes one retained pivot."""
    slots = list(slots)
    if len(slots) <= r:
        return []
    for _ in range(r):
        pivot = slots.pop()
        axis = rng.choice(("X", "Y"))
        for pos in slots:
            meter.cp(pivot, pos, rng.randrange(4))
        if meter.measure(pivot, axis):
            return []
    return slots


def receive(backend, cap, *, seed=None, save=False):
    """The backend only supplies gate flags and measured comparison bits.
    The seed is for software replay. Independent exact randomness is assumed
    in the theoretical guarantee. No noise parameters enter this function.
    """
    receiver = Meter(backend, cap, save)
    from random import SystemRandom

    rng = SystemRandom() if seed is None else Random(seed)
    lag, ref = calibrate(receiver)
    if lag is None:
        return receiver, None
    assert receiver.offset == deadline(cap, lag)
    for _ in range(packets(cap)):
        start = receiver.offset
        old_gates = receiver.gates
        slots = collect(receiver, cap, lag, ref)
        m = len(slots)
        checked, waiting = coordinates(receiver, slots, rng) if m > Q else ([], [])
        valid, r = close(receiver, lag, ref, checked)
        if valid:
            waiting = extra(receiver, waiting, r, rng)
        else:
            waiting = []
        receiver.summary.append(
            (
                start,
                m,
                r,
                int(valid),
                int(receiver.veto),
                len(waiting) if not receiver.veto else 0,
                receiver.gates - old_gates,
            )
        )
        receiver.finish(waiting)
        assert not receiver.live and receiver.offset == start + size(cap, lag)
        ref = {i: ref[i] for i in range(receiver.offset - lag, receiver.offset)}
    assert receiver.offset == N
    return receiver, lag


def simulate(
    cap,
    d=8,
    *,
    flip=0.02,
    seed=2503,
    readout=0.01,
    copies=9,
    flagged=0.0,
    tableau=False,
    save=False,
    labels=None,
):
    """Reproducible synthetic simulation. device.py is from the parent code.
    The checking backend has access to error labels. The decision logic does not.
    A flagged entangler vetoes only its packet and other noise is not inserted.
    """
    import sys
    from pathlib import Path

    sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "code"))
    from device import Pairs, delayed

    if labels is None:
        labels = delayed(N, d, flip, seed=4 * seed)
    gates = Random(4 * seed + 3)

    class Physical(Pairs):
        def cp(self, c, t, p=1):
            super().cp(c, t, p)
            return gates.random() < 1 - (1 - flagged) ** 2

    dev = Physical(*labels, seed=4 * seed + 1, tableau=tableau, readout=readout, copies=copies)
    state, lag = receive(dev, cap, seed=4 * seed + 2, save=save)
    assert state.measured == dev.count["measured_per_node"]
    assert state.gates == dev.count["two_qubit_per_node"]
    out = dict(
        cap=cap,
        selected=lag,
        arrivals=state.offset,
        peak=state.peak,
        flagged_packets=sum(row[4] for row in state.summary),
        pairs=len(state.outputs),
        wrong=dev.audit(state.outputs),
        measured=state.measured,
        entanglers=state.gates,
        records=state.summary,
    )
    if save:
        out.update(trace=state.log, outputs=state.outputs)
    return out


if __name__ == "__main__":
    for b in CAPS:
        for d in (1, 8, 12):
            print(simulate(b, d, seed=2503))
