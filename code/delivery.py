"""A causal controller for stored inputs. No access to injected error labels.

The laboratory instruction stream is defined by comparisons, local controlled
Paulis, classical Pauli frames and fresh local random choices. To replay it
on actual hardware replace the Pairs backend. Physical imperfections are
explicitly separate from the ideal-operation certificates.
"""

from dataclasses import dataclass
from random import Random

from bit_code import R, decode, systematic


@dataclass(frozen=True)
class Design:
    windows: int
    width: int
    powers: tuple
    cap: int = 12
    common: bool = False
    helpers: int = 0


PROFILES = {
    "blind": Design(7, 14, (5, 5, 6, 7, 7, 8)),
    "short": Design(3, 20, (5, 5, 6, 7, 8, 8), common=True),
    "phase": Design(3, 20, (4, 5, 5, 6, 7, 7), common=True),
    "mixed": Design(3, 20, (4, 4, 5, 6, 6, 7), common=True, helpers=111),
}


def windows(n, spec):
    if n < spec.windows * spec.width:
        raise ValueError("short record")
    if spec.windows == 1:
        return [0]
    return [(n - spec.width) * i // (spec.windows - 1) for i in range(spec.windows)]


def choose_lag(rows, spec):
    def score(h):
        j = spec.cap if spec.common else h
        flips = sum(x[i] != x[i - h] for x in rows for i in range(j, len(x)))
        return flips if spec.common else h + flips

    return min(range(1, spec.cap + 1), key=score)


def split(n, d, spec):
    """Each live interval in a residue chain begins just after a measured site."""
    reference = {i for a in windows(n, spec) for i in range(a, a + spec.width)}
    segments = []
    for i in sorted(reference):
        places = []
        for j in range(i + d, n, d):
            if j in reference:
                break
            places.append(j)
        if places:
            segments.append(places)
    auxiliaries = []
    for _ in range(spec.helpers):
        longest = max(segments, key=len)
        if len(longest) < 5:
            raise ValueError("no complete helper group")
        auxiliaries.append(longest[-5:])
        del longest[-5:]
    data = sorted(i for seg in segments for i in seg)
    assert len(data) + len(reference) + 5 * len(auxiliaries) == n
    return data, auxiliaries


def mixed_check(dev, groups, data):
    """Prepare nearly phase-clean pivots and protect against bit errors."""
    keep = []
    for i0, i1, i2, i3, i4 in groups:
        out = [dev.measure(i) for i in (i0, i2, i4)]
        dev.cp(i3, i1)
        agrees = dev.measure(i3) == 0
        if agrees and len(set(out)) == 1 and len(keep) < R:
            dev.correct(i1, z=out[0])
            keep.append(i1)
        else:
            dev.discard(i1)
    if len(keep) < R:
        return False
    masks = systematic(R + len(data))
    bits = []
    for j, h in enumerate(keep):
        for t, word in zip(data, masks):
            if (word >> j) & 1:
                dev.cp(t, h)
        bits.append(dev.measure(h, "Z"))
    support = decode(bits, R + len(data))
    if support is None:
        return False
    for i in support:
        if i >= R:
            dev.correct(data[i - R], x=1)
    return True


def phase_probe(dev, indices):
    """Read one phase parity by sacrificing the first live pair in a set."""
    active = [i for i in indices if i in dev.active]
    if not active:
        return 0, None
    pivot = active[0]
    for i in active[1:]:
        dev.cp(pivot, i)
    return dev.measure(pivot), pivot


def remove_odd(dev, block):
    """Follow the odd child, measuring the half without its used pivot."""
    odd, pivot = phase_probe(dev, block)
    if not odd:
        return 0
    while len(block) > 1:
        m = len(block) // 2
        old, new = block[:m], block[m:]
        if pivot in new:
            old, new = new, old
        bit, other = phase_probe(dev, new)
        if bit:
            block, pivot = new, other
        else:
            block = old
    assert pivot == block[0] and pivot not in dev.active
    return 1


def sieve(dev, data, scales, random):
    order = list(data)
    totals = []
    for s in scales:
        random.shuffle(order)
        b = 1 << s
        odd = 0
        for i in range(0, len(order), b):
            part = order[i : i + b]
            # No physical dummy pairs: absent coordinates contribute zero.
            odd += remove_odd(dev, part + [None] * (b - len(part)))
        totals.append(odd)
    return totals


def audit_batch(dev, checks, random, indices=None):
    """Independent Pauli checks. Each consumes one pivot even on success."""
    live = sorted(dev.active if indices is None else indices)
    if len(live) <= checks:
        return []
    for _ in range(checks):
        pivot = live.pop()
        basis = random.choice(("X", "Y"))
        for t in live:
            dev.cp(pivot, t, random.randrange(4))
        if dev.measure(pivot, basis):
            return []
    return live


def process(dev, profile="blind", *, seed, checks=None, cap_output=None):
    """Run one frame. Only signs, discarded positions and public choices are used.

    Supply independent randomness in an implementation. Random(seed) is used
    here for reproducible tests and is separate from the source RNG.
    """
    spec = PROFILES[profile]
    n = dev.n
    if checks is None:
        checks = (n * n - 1).bit_length()
    random = Random(seed)
    pilots = {j: dev.measure(j) for a in windows(n, spec) for j in range(a, a + spec.width)}
    rows = [[pilots[i] for i in range(a, a + spec.width)] for a in windows(n, spec)]
    lag = choose_lag(rows, spec)
    data, helpers = split(n, lag, spec)
    info = {"pilot": len(pilots), "lag": lag, "n": len(data), "checks": checks}
    if helpers and not mixed_check(dev, helpers, data):
        return [], info
    for i in reversed(data):
        if i - lag in pilots:
            dev.correct(i, z=pilots[i - lag])
        else:
            dev.cp(i, i - lag)
    info["odd"] = sieve(dev, data, spec.powers, random)
    info["before_verify"] = len(dev.active)
    if cap_output is not None:
        for i in sorted(dev.active)[cap_output + checks :]:
            dev.discard(i)
    live = audit_batch(dev, checks, random)
    return live, info


def run(
    profile="blind",
    n=1024,
    d=8,
    p=0.02,
    *,
    seed=2503,
    tableau=False,
    phase_slip=0.0,
    replace=0.0,
    readout=0.0,
    copies=1,
    fault=0.0,
    perfect=False,
    save=False,
    cap_output=None,
):
    from device import Pairs, delayed

    phase, bit = delayed(
        n, d, p, seed=4 * seed, phase_slip=phase_slip, replace=replace, perfect=perfect
    )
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
    live, out = process(dev, profile, seed=4 * seed + 2, cap_output=cap_output)
    out.update(profile=profile, reported=len(live), bad=dev.audit(live), **dict(dev.count))
    if save:
        out.update(instructions=dev.trace, output_slots=live)
    return out
