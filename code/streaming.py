"""Small-buffer alternative. A target never enters two different batches.

Each side needs at most B live *stored* qubits, in addition to a flying
qubit read immediately at a reference position. Released output systems
are never used again. The source must allow time to compare results and
complete the parity checks before the next batch, or an equivalent delay.
"""

from fractions import Fraction as F
from functools import lru_cache
from math import comb
from random import Random

from certificates import rounded, tail
from delivery import PROFILES, audit_batch, choose_lag, windows
from device import Pairs, delayed
from pilots import pilot_bound

PREFIX = 320
PROFILE = PROFILES["blind"]


def dimensions(n, d, buffer):
    cycles = (buffer + d - 1) // d
    groups = (n - PREFIX - d) // (2 * d * cycles)
    s = (groups * n * n - 1).bit_length() if groups else 0
    return cycles, groups, s


def process_stream(dev, buffer=32, *, seed):
    if dev.n <= PREFIX + 36:
        raise ValueError("short stream")
    order = windows(PREFIX, PROFILE)
    samples = []
    k = 0
    for start in order:
        for i in range(k, start):
            dev.discard(i)
        samples.append([dev.measure(i) for i in range(start, start + PROFILE.width)])
        k = start + PROFILE.width
    assert k == PREFIX
    d = choose_lag(samples, PROFILE)
    cycles, groups, s = dimensions(dev.n, d, buffer)
    rng = Random(seed)
    previous = [dev.measure(i) for i in range(k, k + d)]
    k += d
    delivery = []
    peak = 0
    report = []
    for _ in range(groups):
        held = []
        for j in range(cycles):
            take = min(d, buffer - j * d)
            pending = list(range(k, k + take))
            peak = max(peak, len(held) + len(pending))
            for i in range(k + take, k + d):
                dev.discard(i)
            k += d
            after = [dev.measure(i) for i in range(k, k + d)]
            k += d
            for r, i in enumerate(pending):
                if previous[r] == after[r]:
                    dev.correct(i, z=previous[r])
                    held.append(i)
                else:
                    dev.discard(i)
            previous = after
        result = audit_batch(dev, s, rng, held)
        for i in held:
            if i in dev.active and i not in result:
                dev.discard(i)
        report.append((len(held), len(result)))
        delivery.extend(result)
    for i in range(k, dev.n):
        dev.discard(i)
    assert set(delivery) == dev.active and peak <= buffer
    return delivery, dict(
        lag=d, cycles=cycles, batches=groups, checks=s, live_buffer=peak, per_batch=report
    )


def run(
    buffer=32,
    n=1024,
    d=8,
    p=0.02,
    *,
    seed=2503,
    tableau=False,
    readout=0.0,
    copies=1,
    fault=0.0,
    save=False,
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
    live, out = process_stream(dev, buffer, seed=4 * seed + 2)
    out.update(reported=len(live), bad=dev.audit(live), **dict(dev.count))
    if save:
        out.update(instructions=dev.trace, output_slots=live)
    return out


@lru_cache(None)
def good_law(buffer, m, s, p=F(1, 50)):
    """Distribution of yield credited only to completely ideal batches.

    Each target lies between two measured signs. If both innovations vanish
    the pair is kept and good. If exactly one occurs the pair is discarded.
    If both occur it is kept and bad. A batch with any bad kept label thus
    contributes no credit. Each innovation enters exactly one such target.
    """
    a, b = p.as_integer_ratio()
    good = (b - a) ** 2
    reject = 2 * a * (b - a)
    row = [0] + [
        comb(buffer, j) * good**j * reject ** (buffer - j) for j in range(s + 1, buffer + 1)
    ]
    den = b ** (2 * buffer)
    row[0] = den - sum(row)
    law = [1]
    for _ in range(m):
        stage = [0] * (len(law) + len(row) - 1)
        for i, x in enumerate(law):
            for j, y in enumerate(row):
                stage[i + j] += x * y
        law = stage
    assert sum(law) == den**m
    return law, den**m


def quantile(buffer, d, err, n=1024, p=F(1, 50), alpha=F(99, 100)):
    cycles, m, s = dimensions(n, d, buffer)
    law, den = good_law(buffer, m, s, p)
    readout = 2 * n * tail(9, 4, F(1, 100))
    total = 0
    for length in range(len(law) - 1, 0, -1):
        total += law[length]
        success = F(total, den) * (1 - err) - readout - F(1, n * n)
        if success >= alpha:
            return length, success
    return 0, F()


def stream_table():
    for d in range(1, 13):
        err = pilot_bound(d, PREFIX, PROFILE)
        for b in (24, 26, 28, 30, 32, 36, 40, 48, 56, 64, 72, 80, 96):
            cycles, m, s = dimensions(1024, d, b)
            y, g = quantile(b, d, err)
            assert b != 32 or y >= 45
            yield (
                d,
                rounded(err, True),
                b,
                m,
                s,
                y,
                rounded(g),
                m * (s * (2 * b - s - 1) // 2) if b > s else 0,
            )


if __name__ == "__main__":
    print(run())
    for r in stream_table():
        if r[2] == 32:
            print(*r, flush=True)
