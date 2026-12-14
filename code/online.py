"""Online portfolio using the number of *released* pairs as the feedback.

A code callback operates on one frame. It returns the number of pairs
released by the verifier; an abort is zero. No counterfactual rewards or
Bell labels are passed to the controller. The clock includes the fast receiver and the
subsequent comparison menu. The model and horizon are separate inputs.
"""

from dataclasses import dataclass
from fractions import Fraction as F
from math import isqrt, lcm
from random import Random


def ceil_sqrt(n):
    return 1 + isqrt(n - 1)


def length(h, g=None):
    if g is None:
        g = ceil_sqrt(h)
    if not isinstance(g, int) or not 1 <= g <= h:
        raise ValueError("choose an integer 1 <= g <= h")
    return max(56, h * g, 4 * ceil_sqrt(h))


@dataclass(frozen=True)
class Clock:
    N: int
    B: int
    m: int
    J: int
    K: int

    @classmethod
    def default(cls, n, g=None):
        if n < 1:
            raise ValueError("positive horizon required")
        h = max(1, (n - 1).bit_length())
        packet = length(h, g)
        b = min(n, max(1024, h * packet))
        k = 2 * isqrt(isqrt(h))
        return cls(n, b, n // b, k, k)

    @classmethod
    def asymptotic(cls, n):
        return cls.default(n)

    @property
    def inv_gamma(self):
        return ceil_sqrt(ceil_sqrt(self.m))

    @property
    def A(self):
        return self.K * self.J * self.inv_gamma

    @property
    def u(self):
        return max(2, ceil_sqrt(self.m))

    @property
    def scale(self):
        return (self.m * self.J) ** 3


def law(clock, weights):
    """Exact integer masses proportional to a_j=(1-gamma)p_j+gamma/J."""
    assert len(weights) == clock.J and min(weights) > 0
    total = sum(weights)
    return [(clock.inv_gamma - 1) * clock.J * w + total for w in weights]


def update(clock, weights, j, y, rounded=True):
    if not 0 <= y <= clock.K * clock.B:
        raise ValueError("invalid release")
    a = law(clock, weights)
    w = list(weights)
    x = F(y, clock.B) * F(sum(a), a[j])
    assert 0 <= x <= clock.A
    w[j] *= 1 + x / (clock.A * clock.u)
    if not rounded:
        return w
    # Upward rounding after dividing by the OLD total. Error in the
    # logarithm of the total is at most J/scale. Each mass fits O(log N) bits.
    total = sum(weights)
    return [int(-(-F(t) * clock.scale // total)) for t in w]


def select(masses, rng):
    denominator = lcm(*(m.denominator for m in masses))
    masses = [int(m * denominator) for m in masses]
    value = rng.randrange(sum(masses))
    for j, w in enumerate(masses):
        if value < w:
            return j
        value -= w
    raise ArithmeticError("probabilities must sum to one")


def run(clock, execute, *, seed=190, rounded=True, threshold=None):
    """The optional initial receiver is numbered -1. After its first
    subthreshold report use only the menu. The first such report can occur
    in the final frame. A receiver may never use hidden audit information.
    """
    w = [1] * clock.J
    rng = Random(seed)
    log = []
    armed = threshold is None
    for t in range(clock.m):
        if armed:
            j = select(law(clock, w), rng)
            y = execute(j, t, clock)
            w = update(clock, w, j, y, rounded)
        else:
            j = -1
            y = execute(j, t, clock)
            armed = y < threshold
        if not 0 <= y <= clock.B * clock.K:
            raise ValueError("release outside the advertised range")
        log.append((j, y))
    return log


def opportunity(clock, target):
    """Pointwise floor for choosing the even slots below accumulated target.
    This bound covers exact and upward-rounded weights with K=J even.
    """
    assert clock.J % 2 == 0
    return max(
        F(0),
        (1 - F(target, clock.B * clock.A * clock.u) - F(clock.m * clock.J, clock.scale)) / 2,
    )
