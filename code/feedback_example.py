"""A second four-frame example with two bisection circuits, for comparison.

The source, receiver and controller use separate random streams. The two
candidate circuits expect the same input ports. Neither is given the phase
record or told the true source parameters. A 26-bit final check on each
frame budgets 4*2^-26 = 4096^-2. The small-buffer demonstration in the
other panels is a different choice of receiver.
"""

from fractions import Fraction as F
from random import Random

import online
from delivery import process
from device import Pairs, delayed


def run(tableau=False, trace=False, *, policy=190, input_seed=2503, replace=0.01):
    clk = online.Clock(4096, 1024, 4, 2, 1)
    corrections = (clk.m * clk.N**2 - 1).bit_length()
    phase, bit = delayed(clk.N, 8, 0.02, replace=replace, seed=input_seed)
    coin = Random(policy)
    weights = [1, 1]
    table = []
    for t in range(clk.m):
        actions = online.law(clk, weights)
        probability = F(actions[1]) / sum(actions)
        j = online.select(actions, coin)
        start = t * clk.B
        dev = Pairs(
            phase[start : start + clk.B],
            bit[start : start + clk.B],
            seed=300 + t,
            readout=0.01,
            copies=9,
            tableau=tableau,
            save=trace,
        )
        reported, meta = process(dev, ("short", "mixed")[j], seed=560 + t, checks=corrections)
        y = len(reported)
        weights = online.update(clk, weights, j, y, rounded=False)
        new = online.law(clk, weights)
        next_probability = F(new[1]) / sum(new)
        # Only the simulation audit can evaluate 'bad'. It never enters the update.
        table.append(
            (
                t + 1,
                f"{float(probability):.10f}",
                j + 1,
                y,
                f"{float(next_probability):.10f}",
                corrections,
                dev.audit(reported),
            )
        )
    return table


if __name__ == "__main__":
    for row in run():
        print(*row)
