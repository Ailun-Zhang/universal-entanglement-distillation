"""Checks of the changing menu, local group decoder and finite guarantees."""

from fractions import Fraction as F
from itertools import product
from random import Random

from device import Pairs
from finite_menu import SIZES
from grouping import Propagate, count_depth, group, words
from online import Clock, law, opportunity, update
from receiver import Plan, simulate
from rolling import all_clifford


def exposure():
    trials = 0
    for horizon in [
        1,
        2,
        30,
        192,
        256,
        280,
        490,
        500,
        900,
        1000,
        1024,
        1025,
        *SIZES,
        10**6,
        2**81,
        2**324,
    ]:
        for beta in (1, 2, 4, 6):
            z = Plan.make(horizon, beta)
            c = z.clock
            assert c.B * c.m <= c.N < (c.m + 1) * c.B
            assert c.J % 2 == 0 and c.K == c.J
            assert z.group >= c.K and z.L >= z.group
            for cap, q in ((z.fast_cap, z.qf), (z.regular_cap, z.qg)):
                lhs = cap * c.m * c.N**beta
                assert lhs <= 4**q - 1 and (q == 2 or lhs > 4 ** (q - 1) - 1)
                trials += 1
    z = Plan.make(1024)
    assert (z.group, z.L, z.fast_cap, z.regular_cap, z.qf, z.qg, z.threshold) == (
        16,
        56,
        15,
        36,
        12,
        13,
        480,
    )
    return trials


def compare_masks(tableau):
    n = 8
    ps = Random(21891)
    for t in range(72):
        b = [ps.randrange(2) for _ in range(n)]
        p = [ps.randrange(2) for _ in range(n)]
        dev = Pairs(p, b, seed=t, tableau=tableau)
        record = Propagate(dev, list(range(n)))
        packed = sum((x << j) for j, x in enumerate(b + p))
        all_clifford(record, list(range(n)), ps)
        for pos in range(n):
            assert dev.bit[pos] == ((packed & record.u[pos]).bit_count() & 1)
            assert dev.phase[pos] == ((packed & record.v[pos]).bit_count() & 1)
        dev.audit(list(range(n)))
    for k, l in ((1, 4), (2, 3), (3, 2)):
        desc = [(v, z) for z in range(l + 1) for v in words(k, l, z)]
        assert len(desc) == len(set(x for x, z in desc)) == 4 ** (k * l)
        assert sum(F(1, 1 << (count_depth(k, l, z, 56) - 6)) for _, z in desc) <= 1
    # Include a genuine one-tile correction where the literal search runs.
    n = 28
    zc = 0
    for j in range(20):
        b = [int(pos == j) for pos in range(n)]
        dev = Pairs([0] * n, b, seed=j, tableau=tableau)
        kept = group(dev, list(range(n)), 2, 56, Random(1194 + j))
        if len(kept) == 3:
            assert dev.audit(kept) == 0
            zc += 1
    assert zc >= 16
    return dict(binary_masks=72, literal_corrections=zc)


def opportunities():
    trials = 0
    c = Clock.default(4096)
    for paths in product(product(range(2), (0, 1, 1024)), repeat=4):
        w = [1, 1]
        total = 0
        for j, y in paths:
            a = law(c, w)
            assert F(a[0]) / sum(a) >= opportunity(c, total)
            w = update(c, w, j, y, True)
            total += y
            trials += 1
    return trials


def cases():
    return [
        ("direct_plus", 1024, dict(source="plus")),
        ("direct_minus", 1024, dict(source="minus")),
        ("script_only", 1024, dict(source="plus", force_script=0, readout=0)),
        ("delayed", 1024, dict()),
        ("trigger", 4096, dict()),
        ("trigger_flag", 4096, dict(flag=1.0e-4)),
        ("switching", 65536, dict(policy=421)),
        ("longer", 100000, dict()),
    ]


HEADER = "case N frame chosen rule fast_probability candidates q packets released bad measurements entanglers"


def traces():
    for name, n, args in cases():
        z = simulate(n, **args)
        for row in z["frames"]:
            yield name, n, *row.values()


def check(tableau=False):
    out = dict(widths=exposure(), **compare_masks(tableau), opportunities=opportunities())
    for name, n, args in cases()[:6]:
        a = simulate(n, trace=True, **args)
        if tableau:
            assert a == simulate(n, trace=True, tableau=True, **args)
        assert a["incorrect"] == 0
        if name in ("direct_plus", "direct_minus"):
            assert a["total"] == 480
        if name == "script_only":
            assert a["total"] == 300
        if name == "trigger":
            assert len(a["frames"]) == 4 and a["frames"][0]["arm"] == -1
            assert {v["rule"] for v in a["frames"]} == {"lag", "script0"}
        for row in a["frames"]:
            outside = set()
            for item in row["instructions"]:
                if item[0] == "seal":
                    assert item[1] not in outside
                    outside.add(item[1])
                if item[0] == "bilateral":
                    assert not outside.intersection(item[1:3])
                if item[0] in ("basis", "discard", "compare", "frame"):
                    assert item[1] not in outside
            assert set(row["output_slots"]) <= outside
    out["profiles"] = 6
    # Marginal argument of the clean and replacement bounds, using the
    # literal priors of the first 176 signs at the certified delay.
    import finite_menu

    assert finite_menu.pilot_charge() < F(6831, 10**6)
    return out


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stim", action="store_true")
    print(check(parser.parse_args().stim))
