"""A simultaneous guarantee over 12% to 13.6% independent pair flips.

The same pilot rule and the same 99% delay-source requirement are used
throughout. The bound on preassigned schedules concerns the event at
threshold 72. Optimality of 72 itself is asserted only at 13.5%.
"""

from fractions import Fraction as F
from math import comb


def tail(n, start, p):
    return sum(comb(n, k) * p**k * (1 - p) ** (n - k) for k in range(start, n + 1))


def check():
    n = 32768
    delta = 2 * n * tail(9, 5, F(1, 100))
    escape = F(2**25 - 1, 2**32 - 1)
    # a = escape+(1-escape)z increases with z. So does z/a, since its
    # derivative is escape/a^2. Every binomial upper tail used here also
    # increases with its Bernoulli parameter by the uniform coupling.
    z_low, z_high = ((1 - x) ** 16 for x in (F(17, 125), F(3, 25)))
    a_low, a_high = (z + (1 - z) * escape for z in (z_low, z_high))
    assert 0 < z_low < z_high and 0 < a_low < a_high < 1
    b = tail(64, 7, a_low) * (z_low / a_low) ** 7
    p = F((b * 2**112) // 1, 2**112)
    lower = tail(31, 4, p) - delta - F(1, n * n)
    # At most 14 direct and 31*8 filtered opportunities for a first fast
    # hit. A schedule meeting the delayed-source requirement has E[J]<3.
    fast = 262 * (F(22, 25) ** 60 + F(1, 4**20 - 1)) + delta
    mean_cap = 18 * sum(tail(64, (60 * k + 8) // 9, a_high) for k in range(1, 10))
    upper = fast + 3 * mean_cap / 72
    assert lower > F(9928, 10000) and upper < F(748, 1000)
    assert fast < F(124, 1000)
    # Outward decimal endpoints.
    for name, q, sign in (
        ("pilot joint 72", lower, 1),
        ("preassigned joint 72", upper, -1),
        ("without groups any report", fast, -1),
    ):
        m = sign * ((sign * q * 10**12) // 1)
        print(name, ">=" if sign == 1 else "<=", f"{m // 10**12}.{m % 10**12:012d}")


if __name__ == "__main__":
    check()
