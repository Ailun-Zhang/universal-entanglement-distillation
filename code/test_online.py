"""Check actual-delivery feedback on a quantum memory with steering."""

from fractions import Fraction as F

from online import Clock, law, run, update

I = (F(1), F(0), F(1))
P = ((F(1), F(0), F(0)), (F(1, 2), F(1, 2), F(1, 2)))


def times(c, x):
    return tuple(c * t for t in x)


def plus(x, y):
    return tuple(t + s for t, s in zip(x, y))


def tr(x):
    return x[0] + x[2]


def overlap(x, y):
    return x[0] * y[0] + 2 * x[1] * y[1] + x[2] * y[2]


def bad(x, j):
    return times(F(4, 5) * overlap(P[j], x), plus(times(F(3, 8), I), times(F(1, 4), P[j])))


def positive(x):
    return x[0] >= 0 and x[2] >= 0 and x[0] * x[2] >= x[1] ** 2


def conditional():
    # Toy memory. Each code produces 32 pairs, either perfect or with
    # a nonzero Bell label. A scramble and s tests accept that label with
    # the exact probability below. The memory marginal remains I/2 only
    # after nonselective averaging over histories.
    clk = Clock(128, 32, 4, 2, 2)
    s = (clk.m * clk.N**2 - 1).bit_length()
    y = clk.B - s
    collision = F((1 << (2 * clk.B - s)) - 1, (1 << (2 * clk.B)) - 1)
    assert clk.m * collision <= F(1, clk.N**2)
    start = times(F(1, 2), I)
    counts = [0] * (clk.m + 1)
    marg = [times(0, I) for _ in counts]
    costs = [F(), F()]
    rates = []

    def visit(t, mem, weights):
        assert positive(mem)
        counts[t] += 1
        marg[t] = plus(marg[t], mem)
        if t == clk.m:
            return
        a = law(clk, weights)
        probs = [F(w, sum(a)) for w in a]
        total = F()
        for j, pr in enumerate(probs):
            wrong = bad(mem, j)
            clean = plus(times(tr(mem) / 2, I), times(-1, wrong))
            rates.append(tr(wrong) / tr(mem))
            norm = F()
            for out, w in (
                (y, clean),
                (y, times(collision, wrong)),
                (0, times(1 - collision, wrong)),
            ):
                state = times(pr, w)
                norm += tr(state) / pr
                total += tr(state)
                costs[j] += tr(state) * F(y - out, clk.B) / pr
                visit(t + 1, state, update(clk, weights, j, out))
            assert norm == tr(mem)
        assert total == tr(mem)

    visit(0, start, [1] * clk.J)
    assert all(x == start for x in marg)
    assert counts[-1] == 6**clk.m
    assert all(c == clk.m * F(y, clk.B) * F(2, 5) * (1 - collision) for c in costs)
    assert min(rates) < F(2, 5) < max(rates)
    return dict(
        paths=counts[-1],
        conditional_range=[float(min(rates)), float(max(rates))],
        checks=s,
        mean_deficit=float(costs[0]),
    )


def feedback():
    clock = Clock.default(1024)
    assert clock.m == 1 and clock.J == 2 and clock.B == 1024
    assert run(clock, lambda j, t, c: 650, threshold=480) == [(-1, 650)]
    clock = Clock(64 * 80, 64, 80, 4, 4)
    rewards = lambda j, t, c: min(c.B, (j + 1) * 14 + (t * 31 % 11))
    for rounded in [False, True]:
        # Exact weights need not stay small. Test their short-horizon rule.
        sub = clock if rounded else Clock(64 * 5, 64, 5, 4, 4)
        w = [1] * sub.J
        for j, y in run(sub, rewards, rounded=rounded):
            a = law(sub, w)
            m = sum(w)
            x = F(y, sub.B) / F(a[j], sum(a))
            expected = [
                F(t, m) * (1 + int(i == j) * x / (sub.A * sub.u)) for i, t in enumerate(w)
            ]
            w = update(sub, w, j, y, rounded)
            for i, v in enumerate(expected):
                if rounded:
                    assert 0 <= w[i] - sub.scale * v < 1 and w[i] <= 2 * sub.scale
                else:
                    assert w[i] == v * m
    return {"finite_horizon": 1024, "rounded_test_frames": 80, "exact_test_frames": 5}


if __name__ == "__main__":
    print(conditional())
    print(feedback())
