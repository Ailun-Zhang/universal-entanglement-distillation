"""The qubit protocol with a certified first receiver and a growing menu.

The pilot is paid once, in the first frame. Constant signs request immediate
verification of the remaining corrected pairs. Other signs give a lag
estimate. In the base rule a short report enables the online learner. It can
choose the calibrated lag filter (even slots) or a general code (odd slots).
The code here implements the full menu for the tabulated horizons, together
with a callback interface for additional scripts. The universal enumeration
is specified mathematically in Sec. S1. All seeds are for reproducibility.
"""

from dataclasses import dataclass
from fractions import Fraction as F
from random import Random

from delivery import PROFILES, choose_lag
from device import Pairs, delayed
from grouping import PREFIX as SCRIPTS
from grouping import proposals
from online import Clock, ceil_sqrt, law, length, opportunity, select, update
from online import run as schedule
from rolling import PREFIX as PILOT
from rolling import Packet, layout


def width(m, n, capacity, beta=2):
    """Smallest q>=2 with capacity/(4^q-1)<=N^-beta/m."""
    if not isinstance(beta, int) or beta < 1:
        raise ValueError("the integer clock uses a positive integral beta")
    return max(2, ((m * capacity * n**beta).bit_length() + 1) // 2)


@dataclass(frozen=True)
class Plan:
    clock: Clock
    L: int
    group: int
    fast_cap: int
    regular_cap: int
    qf: int
    qg: int
    beta: int

    @property
    def threshold(self):
        return self.fast_cap * max(self.L - 2 * self.qf, 0)

    @property
    def risk(self):
        return self.clock.m * max(
            F(self.fast_cap, 4**self.qf - 1),
            F(self.regular_cap, 4**self.qg - 1) if self.clock.m > 1 else F(),
        )

    @classmethod
    def make(cls, n, beta=2, g=None):
        c = Clock.default(n, g)
        h = max(1, (n - 1).bit_length())
        L = length(h, g)
        short = max(0, c.B - PILOT) // L
        full = c.K * c.B // L
        bound = 4 * ceil_sqrt(h)
        out = cls(
            c,
            L,
            bound,
            short,
            full,
            width(c.m, n, short, beta),
            width(c.m, n, full, beta),
            beta,
        )
        assert out.risk <= F(1, n**beta)
        return out


def calibrate(dev):
    bits = [dev.measure(i, "X") for i in range(PILOT)]
    flat = bits[0] if min(bits) == max(bits) else None
    lag = choose_lag([bits], PROFILES["short"])
    return flat, lag


def filtered(dev, lag, start, pack):
    cycles, lanes = layout(dev.n, lag, prefix=start, limit=8)
    if cycles <= 0:
        return 0
    old = [dev.measure(start + i, "X") for i in range(lanes)]
    count = 0
    for z in range(cycles):
        left = start + (2 * z + 1) * lag
        new = [dev.measure(left + lag + i, "X") for i in range(lanes)]
        for lane in range(lanes):
            t = left + lane
            if old[lane] == new[lane]:
                dev.correct(t, z=old[lane])
                pack.take(t)
                count += 1
            else:
                dev.discard(t)
        old = new
    return count


def compare_clock(clock, mode, threshold, execute, preferred, *, seed=190, rounded=True):
    """Alternative schedules with the original switch and the original masks.

    After the first short report, preferred() returns 0 (lag filter) or
    1 (grouped identity) using the measured pilot. The running charge is
    the cumulative positive deficit from threshold, in pairs. A final
    overshoot costs at most one full frame.
    """
    if not 0 <= threshold <= clock.B:
        raise ValueError("threshold outside a qubit frame")
    budget = clock.B * clock.K * clock.u
    rng = Random(seed)
    w = [1] * clock.J
    active = False
    loss = 0
    history = []
    for t in range(clock.m):
        if not active:
            y = execute(-1, t, clock)
            active = y < threshold
            stage = "startup"
        elif mode == "pilot" and loss < budget:
            j = preferred()
            y = execute(j, t, clock, int(j == 0))
            loss += max(0, threshold - y)
            assert 0 <= y <= clock.B
            stage = "pilot"
        elif mode == "pilot":
            j = select(law(clock, w), rng)
            y = execute(j, t, clock)
            w = update(clock, w, j, y, rounded)
            stage = "menu"
        elif mode == "uniform":
            j = select(law(clock, w), rng)
            y = execute(j, t, clock, F(1, 2))
            stage = "uniform"
        elif mode in ("filter", "group"):
            j = int(mode == "group")
            y = execute(j, t, clock, int(j == 0))
            stage = mode
        else:
            raise ValueError("unknown policy")
        history.append(stage)
    assert loss <= budget + clock.B
    return history


def simulate(
    n,
    *,
    source="delay",
    controller="base",
    x_rate=0.135,
    true_lag=8,
    p=0.02,
    seed=2503,
    policy=190,
    beta=2,
    g=None,
    flag=0.0,
    readout=0.01,
    copies=9,
    tableau=False,
    trace=False,
    scripts=SCRIPTS,
    rounded=True,
    force_script=None,
    replace=0.0,
    phase_slip=0.0,
):
    """One run. Sources include 'delay', 'plus', 'minus' and 'bit'.

    'bit' applies an independent one-sided X with probability x_rate.
    Only the simulation backend receives this law. Controller 'base'
    is the original rounded rule. 'pilot' uses a bounded initial preference
    and then the same update. 'uniform', 'filter' and 'group' are controls
    after exactly the same first receiver. 'group' always selects script 0
    on menu frames. None can consult any unmeasured sign or source label.

    force_script audits the group compiler in isolation and is never used
    for feedback or for selecting a reported experiment. The analytic
    finite bounds for the base menu use the upward-rounded law. A local
    entangler independently flags with probability flag. A packet touched
    by a flag must be discarded. In the generic arm we conservatively
    discard the rest of the frame after the first flagged gate.
    """
    plan = Plan.make(n, beta, g)
    c = plan.clock
    if controller not in ("base", "uniform", "filter", "pilot", "group"):
        raise ValueError("unknown controller")
    if force_script is not None and controller != "base":
        raise ValueError("the isolated script check uses the base controller")
    if source not in ("plus", "minus", "delay", "bit"):
        raise ValueError("unknown source")
    phase, bit = delayed(
        n,
        true_lag,
        p,
        seed=seed * 8,
        perfect=source != "delay",
        phase_slip=phase_slip,
        replace=replace,
    )
    if source == "bit":
        if phase_slip or replace or not (0 <= x_rate <= 1):
            raise ValueError("supply a single bit-flip probability in [0,1]")
        errors = Random(seed * 8)
        bit = [int(errors.random() < x_rate) for _ in range(n)]
    if source == "minus":
        phase = [v ^ 1 for v in phase]
    if c.B < 2 * PILOT or not plan.threshold:
        return dict(total=0, incorrect=0, frames=[], estimated_lag=None)
    arms = [1] * c.J
    flat = lag = None
    log = []

    def frame(j, t, clock, fixed=None):
        nonlocal arms, flat, lag
        i = t * c.B
        gen = Random(8 * seed + 1 + 1000003 * t)
        rng = Random(8 * seed + 2 + 1000003 * t)
        dev = Pairs(
            phase[i : i + c.B],
            bit[i : i + c.B],
            seed=8 * seed + 4 + 1000003 * t,
            readout=readout,
            copies=copies,
            tableau=tableau,
            save=trace,
        )
        prob = F(1)
        if force_script is not None:
            j = 2 * force_script + 1
        elif j < 0 and t == 0:
            flat, lag = calibrate(dev)
        elif fixed is not None:
            prob = F(fixed)
        elif j >= 0:
            a = law(c, arms)
            prob = F(sum(a[::2])) / sum(a)
            assert prob >= opportunity(c, sum(r["reported"] for r in log))
        general = j >= 0 and j % 2 == 1
        q = plan.qg if general else plan.qf
        cap = plan.regular_cap if general else plan.fast_cap
        if 2 * q >= plan.L:
            raise ValueError("packet too short for the requested safety exponent")
        pack = Packet(dev, q, plan.L, rng, flagged=flag, flags_seed=8 * seed + 5 + 1000003 * t)
        pack.stop_after_flag = general
        if general:
            code = j // 2
            if code >= len(scripts):
                raise ValueError("supply the next admitted fixed script")
            kind = f"script{code}"
            assert scripts[code][0] <= c.K and scripts[code][1] <= c.K
            cnt = 0
            for pos in proposals(dev, plan.group, plan.L, gen, scripts[code]):
                pack.take(pos)
                cnt += 1
        elif j < 0 and flat is not None:
            kind = "direct"
            cnt = plan.fast_cap * plan.L
            off = PILOT if t == 0 else 0
            for pos in range(off, off + cnt):
                if flat:
                    dev.correct(pos, z=1)
                pack.take(pos)
        else:
            kind = "lag"
            cnt = filtered(dev, lag, PILOT if t == 0 else 0, pack)
        out = pack.close()
        assert len(pack.flags) <= cap and len(pack.flags) == cnt // plan.L
        y = len(out)
        if force_script is None and j >= 0 and fixed is None:
            arms = update(c, arms, j, y, rounded)
        data = dict(
            frame=t + 1,
            arm=j,
            rule=kind,
            fast_probability=f"{float(prob):.10f}",
            candidates=cnt,
            q=q,
            packets=len(pack.flags),
            reported=y,
            bad=dev.audit(out),
            measurements=dev.count["measured_per_node"],
            entanglers=dev.count["two_qubit_per_node"],
        )
        if trace:
            data.update(instructions=dev.trace, output_slots=out, frame_stopped=pack.stopped)
        log.append(data)
        return y

    if controller == "base":
        schedule(c, frame, seed=policy, rounded=rounded, threshold=plan.threshold)
    else:
        decisions = compare_clock(
            c,
            controller,
            plan.threshold,
            frame,
            lambda: int(flat is not None),
            seed=policy,
            rounded=rounded,
        )
        for stage, data in zip(decisions, log):
            data["stage"] = stage
    return dict(
        total=sum(r["reported"] for r in log),
        incorrect=sum(r["bad"] for r in log),
        frames=log,
        estimated_lag=lag,
    )


if __name__ == "__main__":
    import argparse
    import json

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--n", type=int, default=1024)
    parser.add_argument("--source", choices=["plus", "minus", "delay", "bit"], default="delay")
    parser.add_argument("--lag", type=int, default=8)
    parser.add_argument("--stim", action="store_true")
    parser.add_argument("--seed", type=int, default=2503)
    parser.add_argument("--flag", type=float, default=0.0)
    parser.add_argument(
        "--controller", choices=("base", "pilot", "uniform", "filter", "group"), default="base"
    )
    parser.add_argument("--x-rate", type=float, default=0.135)
    parser.add_argument("--policy", type=int, default=190)
    a = parser.parse_args()
    print(
        json.dumps(
            simulate(
                a.n,
                source=a.source,
                controller=a.controller,
                x_rate=a.x_rate,
                policy=a.policy,
                true_lag=a.lag,
                tableau=a.stim,
                seed=a.seed,
                flag=a.flag,
            ),
            indent=2,
        )
    )
