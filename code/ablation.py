"""Analytic comparison of controllers with the same clock and circuits.

The reward laws refer to the specified input models. The all-input error
limit covers each selected arm. No simulation enters these bounds.
"""

from fractions import Fraction as F
from math import prod
from certificates import rounded, tail
from finite_menu import SCALE, count_law, mix, pilot_charge, row
from receiver import Plan
from rolling import layout, PREFIX
from receiver import compare_clock

ALPHA = F(99, 100)
P = F(27, 200)
N = 32768
EPS = F(1, N * N)
LOCAL = F(1, 100)
D = 8


def vote(n):
    return 2 * n * tail(9, 4, LOCAL)


def directed(z, upper=False):
    w = 1 << 112
    return F(-(-z * w // 1) if upper else z * w // 1, w)


def scheduled_delay(n, flag):
    """Same first receiver, then the filter on every remaining frame.

    When the nonconstant pilot selects the true lag, the policy with
    bounded pilot preference makes the same choices at these horizons.
    """
    v = Plan.make(n)
    c = v.clock
    assert c.B * c.K * c.u >= (c.m - 1) * v.threshold
    first, rest = [count_law(prod(layout(c.B, D, prefix=k)), v.L, v.qf, flag) for k in (PREFIX, 0)]
    dist = mix(first, rest, c.m, F(1))
    rate = 1 - pilot_charge()
    gap = vote(n) + F(1, n**2)

    def bound(k):
        return rate * F(sum(dist[k:]), SCALE) - gap

    j = next(k for k in range(len(dist) - 1, -1, -1) if bound(k) >= ALPHA)
    assert bound(j + 1) < ALPHA
    return j * (v.L - 2 * v.qf), bound(j), bound(j + 1)


def delay_table():
    for n in (1024, 4096, 32768, 100000):
        for f in (F(), F(1, 10000)):
            base = row(n, f)
            v = Plan.make(n)
            k, p, next_value = scheduled_delay(n, f)
            yield (
                n,
                str(f),
                v.clock.m,
                v.clock.B * v.clock.K * v.clock.u,
                base[11],
                base[-1],
                k,
                rounded(p, False, 12),
                rounded(next_value, True, 12),
            )


def chance(p):
    # With noiseless readout the only tested description in this group
    # is the zero word. A nonzero label escapes seven Z checks with prob h.
    u = (1 - p) ** 16
    h = F(2**25 - 1, 2**32 - 1)
    a = u + (1 - u) * h
    enough = tail(64, 6, a)
    b = enough * (u / a) ** 7
    # Credit the first full packet only. A group emits nine pairs.
    s = directed(b)
    assert 0 < s <= b < 1
    no_script = 262 * ((1 - p) ** 60 + F(1, 4**20 - 1)) + vote(N)
    base = 1 - (1 - s / 2) ** 31 - vote(N) - EPS
    pilot = tail(31, 3, s) - vote(N) - EPS
    return u, a, enough, s, no_script, base, pilot


def comparisons():
    v = Plan.make(N)
    c = v.clock
    assert (c.m, c.B, c.J, v.group, v.L, v.qf, v.qg, v.fast_cap) == (
        32,
        1024,
        2,
        16,
        60,
        20,
        21,
        14,
    )
    assert c.B * c.K * c.u >= (c.m - 1) * v.threshold
    u, a, w, b, no_script, base, pilot = chance(P)
    assert b > F(31828, 100000)
    assert no_script < F(444, 10000)
    assert base > F(9945, 10000)
    assert pilot > F(995, 1000)
    target, p_delay, _ = scheduled_delay(N, F(0))
    assert target == 4680 and p_delay > F(99074, 100000)
    # A fixed schedule may correlate all choices. Its random seed is
    # independent of the data, the post-pilot record and the masks.
    # On a noiseless nonconstant pilot, startup <=140 and each later
    # filter <=160. Under the stationary delayed source the probability
    # of zero label on a fixed 16-site group is 2^-8 (49/50)^8.
    zero_phase = F(49, 50) ** 8 / 256
    prior = F(1, 128) * F(49, 50) ** 168
    meanG = F(18 * 9 * 64, 60) * (zero_phase + F(1, 128))
    assert meanG < F(193, 100)
    max_g = (140 + 31 * 160 - target * (ALPHA - prior - vote(N))) / (160 - meanG)
    assert max_g < 3
    # Given g choices of G on an empty first frame, all choices offer
    # fewer than seven emitting groups with probability (1-w)^g.
    # Jensen gives the lower bound for arbitrary random g, E g < 3.
    wc = directed(w, True)
    blind = 1 - (1 - wc) ** 3 + no_script
    assert blind < F(932, 1000)
    # Each script packet needs 60 candidates from nine-per-group emissions.
    # A stronger threshold-specific upper bound follows by Markov.
    mean_X = F(18) * sum(tail(64, (60 * j + 8) // 9 - 1, a) for j in range(1, 10))
    blind72 = no_script + 3 * mean_X / 72
    assert blind72 < F(437, 1000)
    low = chance(F(11, 100))  # only the 72-pair statement extends to this interval
    high = chance(F(136, 1000))
    assert low[-1] >= high[-1] > ALPHA
    return [
        ("clean_group", u, "exact"),
        ("emitting_group", a, "exact"),
        ("seven_or_more", w, "upper"),
        ("first_packet", b, "lower"),
        ("without_group_report1", no_script, "upper"),
        ("base_joint18", base, "lower"),
        ("pilot_joint72", pilot, "lower"),
        ("delay_pilot_joint4680", p_delay, "lower"),
        ("delay_group_mean", meanG, "upper"),
        ("fixed_schedule_expected_group_frames", max_g, "upper"),
        ("fixed_schedule_bit_joint1", blind, "upper"),
        ("fixed_schedule_bit_joint72", blind72, "upper"),
        ("pilot_joint72_bit_at_0.136", high[-1], "lower"),
    ]


def summary_table():
    for name, x, way in comparisons():
        yield (
            name,
            rounded(x, False, 13) if way != "upper" else "",
            rounded(x, True, 13) if way != "lower" else "",
        )


def branch_totals(data):
    import csv

    names = {"trigger": 4096, "switching": 65536, "longer": 100000}
    with (data / "trajectories.csv").open(encoding="utf8") as f:
        runs = list(csv.DictReader(f))
    for name, n in names.items():
        r = [z for z in runs if z["case"] == name]
        assert len(r) == Plan.make(n).clock.m and all(int(z["N"]) == n for z in r)

        def total(prefix, key):
            return sum(int(z[key]) if key else 1 for z in r if z["rule"].startswith(prefix))

        yield (
            name,
            n,
            total("lag", None),
            total("script", None),
            total("lag", "released"),
            total("script", "released"),
            sum(int(z["bad"]) for z in r),
        )


def test_switch():
    # Histories are used here only to exercise the clock. In particular
    # drive the loss all the way to the switch without allocating qubits.
    from online import Clock

    c = Clock.default(N)
    for x in (0, 1):
        stages = compare_clock(c, "pilot", 280, lambda j, t, c, fixed=None: 0, lambda: x)
        assert stages == ["startup"] + 31 * ["pilot"]
    # Trigger the true fallback scale of the actual clock on low reports.
    plan = Plan.make(2**18)
    c = plan.clock
    b = -(-(c.B * c.K * c.u) // plan.threshold)
    events = []

    def take(j, t, c, fixed=None):
        events.append(j)
        return 0

    stages = compare_clock(c, "pilot", plan.threshold, take, lambda: 1)
    assert (
        stages[0] == "startup"
        and stages[1 : 1 + b] == b * ["pilot"]
        and stages[1 + b :]
        and set(stages[1 + b :]) == {"menu"}
    )
    assert events[: 1 + b] == [-1] + [1] * b
    return {"frames": c.m, "budget": b, "fallback": len(stages) - 1 - b}


def tables(write, data):
    write(
        "branches.csv",
        "case N lag_frames group_frames lag_pairs group_pairs bad",
        branch_totals(data),
    )
    write(
        "delay_controls.csv",
        "N herald frames loss_budget base_pairs base_G_lower filter_and_pilot_pairs G_lower next_packet_bound",
        delay_table(),
    )
    write("separation.csv", "quantity lower upper", summary_table())


if __name__ == "__main__":
    for item in summary_table():
        print(*item)
    for item in delay_table():
        print(*item)
    print(test_switch())
