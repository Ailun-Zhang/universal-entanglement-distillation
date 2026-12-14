"""Finite exact cross-checks of the two-level binary decisions and light cones.

This tests logical noise bookkeeping, not coherent encoding or decoding
hardware. No physical channel or operator tomography is being simulated.
"""

from fractions import Fraction as F

from encoded_table import gate_survival
from golay_soft import (
    LEADERS,
    MASK,
    channel,
    inner_masses,
    max_posterior,
    parity,
    round_up,
    syndrome,
    verify_code,
)


def relevant_gates(operations, wire, axis):
    """Backwards Pauli light cone for one local logical axis.

    Use globally distinct wire identifiers up to terminal disposal. Gate
    labels follow blind_buffer.py. Pauli frame updates do not change
    binary Pauli support. Earlier measured wires can enter the backwards
    cone only through an earlier interaction. Count each joint gate once.
    """
    p = {"X": 1, "Z": 2, "Y": 3}[axis]
    labels = {wire: p}
    touched = 0
    for op in reversed(operations):
        if op[0] == "basis":
            _, i, gate = op
            x = labels.get(i, 0)
            if gate == "H":
                labels[i] = (x & 1) * 2 + (x >> 1)
            elif gate == "S":
                labels[i] = x ^ ((x & 1) << 1)
            else:
                raise ValueError(gate)
        elif op[0] == "couple":
            _, i, j, g, *_ = op
            u, v = labels.get(i, 0), labels.get(j, 0)
            if u or v:
                touched += 1
            cross = ((v & 1) & (g >> 1)) ^ ((v >> 1) & (g & 1))
            labels[i] = u ^ (cross << 1)
            labels[j] = v ^ (g if u & 1 else 0)
    return touched


def independent_masses(theta):
    """Direct convolution of the 23 individual paired checks."""
    r = [1] + [0] * 4095
    a, b = theta.as_integer_ratio()
    for i in range(23):
        v = syndrome(1 << i) | 2048
        r = [(b - a) * r[j] + a * r[j ^ v] for j in range(4096)]
    rows, den = inner_masses(theta)
    assert sum(r) == den
    for s in range(2048):
        assert (r[s], r[s | 2048]) == rows[LEADERS[s].bit_count()]
    return den


def posteriors():
    # A soft MAP decoder is not a bounded-distance decoder. Check three
    # successes and one high-weight counterexample (73 physical errors).
    # In the latter the preferred parity is 0 even though the true bit is 1.
    base = F(1, 50)
    tested = 0
    for coords in [(), (0,), (2, 4), (1, 4, 7)]:
        v = [0] * 23
        for k in coords:
            v[k] = MASK
        v[10] ^= 7
        v[14] ^= 1
        hs = [syndrome(x) for x in v]
        outer = sum(parity(a) << i for i, a in enumerate(v))
        got = max_posterior(hs, syndrome(outer), base)
        if len(coords) == 3:
            assert got == 0 and parity(outer) == 1
        else:
            assert got == parity(outer)
        tested += 1
    return tested


def gate_audit():
    """Push all 15 nonidentity faults through a fixed local circuit."""

    def through(x, op):
        a = list(x)
        if op[0] == "basis":
            i, kind = op[1:]
            u = a[i]
            a[i] = ((u & 1) << 1) | (u >> 1) if kind == "H" else u ^ ((u & 1) << 1)
        elif op[0] == "couple":
            i, j, g = op[1:4]
            u, v = a[i], a[j]
            a[i] ^= 2 * (((v & 1) & (g >> 1)) ^ ((v >> 1) & (g & 1)))
            if u & 1:
                a[j] ^= g
        return a

    ops = [
        ("couple", 0, 1, 1),
        ("basis", 0, "H"),
        ("couple", 2, 3, 2),
        ("basis", 2, "S"),
        ("couple", 1, 3, 3),
        ("couple", 4, 2, 1),
        ("basis", 3, "H"),
        ("couple", 4, 0, 1),
    ]
    results = []
    for j in range(5):
        for axis, mask in [("X", 2), ("Y", 3), ("Z", 1)]:
            count = 0
            for loc, op in enumerate(ops):
                if op[0] != "couple":
                    continue
                toggled = 0
                for err in range(1, 16):
                    x = [0] * 5
                    x[op[1]] = err & 3
                    x[op[2]] = err >> 2
                    for gate in ops[loc + 1 :]:
                        x = through(x, gate)
                    toggled += parity(x[j] & mask)
                assert toggled in (0, 8)
                count += int(toggled > 0)
            assert relevant_gates(ops, j, axis) == count
            results.append(count)
    return results


if __name__ == "__main__":
    verify_code()
    for h in [0, 333, 396, 500]:
        t = round_up(channel(h))
        independent_masses(t)
    print("joint counts verified:", 4 * 4096)
    print("posterior tests:", posteriors())
    print("independent reverse cone counts:", gate_audit())
    assert gate_survival(21, 8, 396) == 1
    assert 0 < gate_survival(31, 0, 500) < 1
    print("gate survival bounds verified")
