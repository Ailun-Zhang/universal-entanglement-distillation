"""Exact finite comparison of rounded adaptive weights and a frozen fair draw.

Run with Python 3.10 or newer. Only the standard library is used. All decisions,
probability bounds, and printed decimal enclosures use integer or rational
arithmetic. The source has independent X errors on otherwise perfect Bell pairs.
"""
from fractions import Fraction as F
from math import comb, isqrt

N = 32768
B = 1024
M = 31                     # number of menu frames after a first-frame switch
P = 262144                 # weight grid
D = 73728                  # denominator in the selected weight multiplier
EPS = F(1, N*N)
MAX_Y = 32*280
X = F(27, 200)


def up(x):
    return -(-x.numerator // x.denominator)


def edge(x, upper=False, digits=12):
    """Directed decimal enclosure, including when x is exactly representable."""
    z = x*10**digits
    v = up(z) if upper else z.numerator // z.denominator
    return f'{v // 10**digits}.{v % 10**digits:0{digits}d}'


def interval(name, lo, hi):
    assert 0 <= lo <= hi
    print(f'{name}: [{edge(lo)}, {edge(hi, True)}]')


def check_clock():
    h = (N-1).bit_length()
    g = 1+isqrt(h-1)
    length = max(56, 4*g, h*g)
    framesize = max(1024, h*length)
    m = N // framesize
    j = k = 2*isqrt(isqrt(h))
    u = 1+isqrt(m-1)
    inv_gamma = 1+isqrt(u-1)
    fast, generic = (B-176)//length, k*B//length
    qf, qg = [max(2, ((m*t*N*N).bit_length()+1)//2) for t in (fast, generic)]
    assert (h, g, length, framesize, m, j, k) == (15, 4, 60, B, 32, 2, 2)
    assert (fast, generic, qf, qg, inv_gamma, u) == (14, 34, 20, 21, 3, 6)
    assert (M, P, D) == (m-1, (m*j)**3, B*k*j*inv_gamma*u)
    assert m*max(F(fast, 4**qf-1), F(generic, 4**qg-1)) <= EPS
    assert max((B-z)//(2*z)*min(z, 8) for z in range(1, 13))//length == 8


def arm_bounds():
    e = sum(F(comb(9, k)*99**(9-k), 100**9) for k in range(5, 10))
    eta = 2*e*(1-e)
    s = 1-eta
    assert eta > F(1, 4**20-1)
    c = (1-X)**60*s**40                    # clean fast packet and no parity read error
    h = c+eta                                # dirty-only readout contribution included
    assert h < F(167, 10**6)
    z = (1-X)**16
    a = z*s**7+(1-z)*(2**25-s**7)/(4**16-1)
    def block(t):
        # Probability that these t of the nine accepted candidates are clean.
        return (z*s**7+(1-z)*(2**7*4**(9-t)-s**7)/(4**16-1))/a
    b = [F(comb(64,j))*a**j*(1-a)**(64-j) for j in range(65)]
    assert sum(b) == 1
    first = sum(b[7:])*block(9)**6*block(6)*s**42
    second = sum(b[14:])*block(3)**2*block(9)**6*s**42
    lo = 18*(first+second)
    hi = lo+18*7*sum(b[20:])+162*eta
    assert F(579,100) < lo <= hi < F(5793,1000)
    assert first > F(318,1000)
    assert hi/18 < F(322,1000)
    assert 2*first-hi/18 > F(314,1000)
    assert 8*h < F(134,100000)
    assert 160*h < F(27,1000)
    interval('single parity error', eta, eta)
    interval('fast packet release upper limit', h, h)
    interval('identity group acceptance', a, a)
    interval('identity script mean', lo, hi)
    interval('fast filter mean, all pilot lags', F(0), 160*h)
    # Optional scale check for the frozen comparator. The pilot is all zero
    # with probability s^176. Given that pilot, the inferred lag is one.
    # A clean-read lag-1 frame has 511 eligible targets and 8 full packets.
    # Conditional on the pilot, all 14 direct packet checks are independent.
    fixed_lo = s**176*(280*c+(1-h**14)*M*(lo+160*s**512*c)/2)-MAX_Y*EPS
    fixed_hi = 280*h/(1-h**14)+M*(hi+160*h)/2
    interval('frozen mean Y times all-pass', fixed_lo, fixed_hi)
    return lo, hi, h


def rounded_step(w, j, y):
    """Weights are ordered (filter, identity). Normalize by the OLD sum."""
    t = sum(w)
    a = F(4*w[j]+t, 6*t)
    u = [F(x*P, t) for x in w]
    u[j] *= 1+F(y,D)/a
    return tuple(up(x) for x in u)


def choice(w):
    return F(1,6)+F(2*w[1],3*sum(w))


def mean_bound():
    # p(1-p)/a <= 3/5 since p^2-(3/5)p+1/10 is strictly positive.
    assert F(3,5)**2 < 4*F(1,10)
    step = F(3,5)*F(162,D)+F(1,P)
    assert (M-1)*step < F(4,100)
    assert F(54,100)+step < F(542,1000)
    assert F(1,6)+F(2,3)*F(54,100) < F(527,1000)
    positive = F(527,1000)*F(322,1000)+F(134,100000)
    rounding = 2*positive*F(542,1000)/P
    variance = F(1,4)-F(4,100)**2
    mu_min, mu_max, fast_max = F(579,100), F(5793,1000), F(27,1000)
    lower = variance*(mu_min/(D+243)-fast_max/D)-rounding
    upper = F(1,4)*mu_max/D+rounding
    assert lower > 0
    interval('mean normalized identity-weight drift', lower, upper)
    h = F(167,10**6)
    # The first-frame non-switch probability is at most h^14.
    gain_lo = (1-h**14)*F(2,3)*comb(M,2)*lower*(mu_min-fast_max)
    gain_hi = F(2,3)*comb(M,2)*upper*mu_max
    interval('mean increase, raw release', gain_lo, gain_hi)
    passed_lo, passed_hi = gain_lo-MAX_Y*EPS, gain_hi+MAX_Y*EPS
    interval('mean increase, Y times all-pass', passed_lo, passed_hi)
    assert passed_lo > F(333,10000) and passed_hi < F(366,10000)


def event_bound():
    delta = {}
    for arm, y in [(0,20),(1,18)]:
        w = rounded_step((1,1),arm,y)
        v = rounded_step(w,arm,0)
        assert rounded_step(v,arm,0) == v
        shifts = (choice(w)-F(1,2), choice(v)-F(1,2))
        want = ((-F(3,32777),-F(71,786435)),(F(1,12291), F(21,262145)))
        assert shifts == want[arm]
        delta[arm] = tuple(map(abs,shifts))
    a_min, a_max = min(delta[1]), max(delta[1])
    b_max = max(delta[0])
    g0,g1,f1 = F(318,1000),F(322,1000),F(134,100000)
    single = F(314,1000)
    z0,z1 = 1-(g1+f1)/2, 1-g0/2
    d0,d1 = g0-f1,g1
    first_zero = 1-14*F(167,10**6)
    lo = first_zero*F(comb(M,2),2)*(
        single*d0*a_min*(z0-d1*a_max)**(M-2)
        - f1*d1*b_max*(z1+d1*b_max)**(M-2))
    hi = F(comb(M,2),2)*g1*d1*a_max*z1**(M-2)
    interval('increase in P(Y>=36)', lo, hi)
    interval('increase in P(Y>=36 and all-pass)', lo-EPS, hi+EPS)
    assert lo-EPS > F(11,10**6) and hi+EPS < F(13,10**6)


if __name__ == '__main__':
    check_clock()
    arm_bounds()
    mean_bound()
    event_bound()
    print('All rational comparisons passed.')
