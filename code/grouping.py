"""Small-group Bell-label decoder.

A group has l tiles of k outputs. The all-zero label has a one-bit
description. A nonzero label uses a leading bit, l flags, then the 2k
literal coordinates of every bad tile. A random Clifford and its complex
conjugate turn prefix comparisons into checks on the unknown label. The
decoder uses the known Clifford and the observed comparison results only.
"""

from itertools import combinations, product

from rolling import all_clifford


def count_depth(k, l, z, L):
    return (1 if z == 0 else 1 + l + 2 * k * z) + (L - 1).bit_length()


def words(k, l, z):
    """Enumerate packed candidate words, low M bits X, upper M bits Z."""
    if z == 0:
        yield 0
        return
    M = k * l
    for places in combinations(range(l), z):
        for errors in product(range(1, 1 << (2 * k)), repeat=z):
            yield sum(
                (((a & ((1 << k) - 1)) | ((a >> k) << M)) << (j * k))
                for a, j in zip(errors, places)
            )


class Propagate:
    """Run a physical Clifford while recording its binary linear action.
    Each mask represents a linear functional of the input error bits.
    """

    def __init__(self, dev, loc):
        self.dev = dev
        m = len(loc)
        self.u = {p: 1 << i for i, p in enumerate(loc)}
        self.v = {p: 1 << (m + i) for i, p in enumerate(loc)}

    def basis(self, i, g):
        self.dev.basis(i, g)
        if g == "S":
            self.v[i] ^= self.u[i]
        elif g == "H":
            self.u[i], self.v[i] = self.v[i], self.u[i]
        else:
            raise ValueError("expected H or S")

    def cp(self, c, t):
        self.dev.cp(c, t)
        self.u[t] ^= self.u[c]
        self.v[c] ^= self.v[t]


def group(dev, loc, k, L, rng):
    """Return unmeasured corrected candidates after the first match."""
    assert loc and len(loc) % k == 0 and len(set(loc)) == len(loc)
    l = len(loc) // k
    M = len(loc)
    circ = Propagate(dev, loc)
    all_clifford(circ, loc, rng)
    observations = []
    for z in range(l + 1):
        depth = count_depth(k, l, z, L)
        if depth >= M:
            break
        while len(observations) < depth:
            i = loc[len(observations)]
            observations.append((circ.u[i], dev.measure(i, "Z")))
        for x in words(k, l, z):
            if all(((f & x).bit_count() & 1) == b for f, b in observations):
                rest = loc[depth:]
                for i in rest:
                    u = (x & circ.u[i]).bit_count() & 1
                    v = (x & circ.v[i]).bit_count() & 1
                    if u or v:
                        dev.correct(i, x=u, z=v)
                return rest
    for i in loc[len(observations) :]:
        dev.discard(i)
    return []


def identity(dev, loc):
    assert len(loc) == 1
    return loc


def consecutive(dev, loc):
    """A second short script. Remove the sign of the preceding site."""
    s, t = loc
    dev.correct(t, z=dev.measure(s, "X"))
    return [t]


# Every menu used for the tabulated experiments has at most two general
# slots. Longer horizons can supply additional fixed short scripts, with
# explicit input length, output count and operational resource allowances.
PREFIX = ((1, 1, identity), (2, 1, consecutive))


def proposals(dev, bound, L, rng, script):
    ell, k, call = script
    assert 1 <= k <= bound and 1 <= ell
    size = bound // k
    for left in range(0, dev.n - ell + 1, ell * size):
        loc = []
        for i in range(left, min(left + ell * size, dev.n - ell + 1), ell):
            proposed = call(dev, list(range(i, i + ell)))
            assert len(proposed) == k
            loc.extend(proposed)
        assert len(loc) <= bound
        yield from group(dev, loc, k, L, rng)
