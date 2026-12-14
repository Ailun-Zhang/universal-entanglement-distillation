"""Local, time-resolved CHSH game. No two-qubit gates or quantum memory.

Pre-register the record length and the role pattern. At a reference measure
X on each side. At each target use fresh independent fair setting bits u,v.
A_0=Z, A_1=X, B_v=(Z+(-1)^v X)/sqrt(2). Encode +1 as zero, -1 as one.
No target is dropped. Replace no-clicks *on each arm* by private independent
fair outputs before analysis. The prespecified trial clock must be retained.
The null assumes independence of current settings and no communication about
them between laboratories before the outcomes are fixed.
"""

from __future__ import annotations

import argparse
import csv
from fractions import Fraction as F
from functools import lru_cache
from math import comb, exp, fsum, isqrt, lgamma, log, sqrt
from random import Random

REFERENCE = frozenset((0, 1, 2, 4, 5, 8, 10))
LAGS = range(1, 15)
ALPHA = F(1, 100)


def reference(i):
    return i % 15 in REFERENCE


def edges(n, h):
    return [(j - h, j) for j in range(h, n) if reference(j - h) and not reference(j)]


@lru_cache(maxsize=None)
def critical(m, alpha=ALPHA):
    """Smallest wins k giving a Bonferroni-corrected test at family size alpha."""
    budget = alpha / len(LAGS)
    den = 4**m
    term = 3**m
    current = 0
    for k in range(m, -1, -1):
        if (current + term) * budget.denominator > budget.numerator * den:
            return k + 1, F(current, den)
        current += term
        if k:
            term = term * k // (3 * (m - k + 1))
    raise ArithmeticError("invalid confidence level")


def upper_tail(n, k, p):
    """Exact with a rational probability. Handles k=n+1."""
    if k > n:
        return F()
    if k <= 0:
        return F(1)
    a, b = p.as_integer_ratio()
    mass = comb(n, k) * a**k * (b - a) ** (n - k)
    total = mass
    for j in range(k, n):
        mass = mass * (n - j) * a // ((j + 1) * (b - a))
        total += mass
    return F(total, b**n)


def score_lag(records, h):
    """The crossed-pair score uses only earlier local results for relabeling."""
    pairs = edges(len(records), h)
    count = 0
    for i, j in pairs:
        _, _, a, b = records[i]
        u, v, A, B = records[j]
        count += int((A ^ B) == (u & (v ^ a ^ b)))
    return len(pairs), count


def analyze(records):
    for i, (u, v, a, b) in enumerate(records):
        if (
            a not in (0, 1)
            or b not in (0, 1)
            or (reference(i) and (u, v) != (None, None))
            or (not reference(i) and (u not in (0, 1) or v not in (0, 1)))
        ):
            raise ValueError(f"Missing result, nonbinary outcome or wrong role on trial {i}")
    out = []
    for h in LAGS:
        m, w = score_lag(records, h)
        if not m:
            raise ValueError("incomplete period")
        k, _ = critical(m)
        # p-value adjusted for searching all fourteen lags. The lags need not
        # be independent. A crossing is not a confidence set for the lag.
        pv = min(F(1), len(LAGS) * upper_tail(m, w, F(3, 4)))
        out.append((h, m, w, k, 8 * w / m - 4, float(pv), pv <= ALPHA))
    return out


def win_prob(v, p=F(1, 50)):
    return 0.5 + sqrt(2) * float(v * (1 + (1 - 2 * p) * v)) / 8


def exact_power(n, h, v, p=F(1, 50)):
    """Rigorous lower bound at the true lag. v is a per-emission contrast."""
    m = len(edges(n, h))
    k, pnull = critical(m)
    unit = 10**13
    lower_root = F(isqrt(2 * unit**2), unit)
    prob = F(1, 2) + lower_root * v * (1 + (1 - 2 * p) * v) / 8
    return m, k, pnull, model_tail(m, k, prob)


@lru_cache(maxsize=None)
def model_tail(m, k, w):
    return upper_tail(m, k, w)


def smooth_power(n, h, v, p=0.02):
    """For plotting only. The reference values are obtained by exact_power."""
    m = len(edges(n, h))
    k, _ = critical(m)
    w = win_prob(v, p)
    return fsum(
        exp(
            lgamma(m + 1)
            - lgamma(j + 1)
            - lgamma(m - j + 1)
            + j * log(w)
            + (m - j) * log(1 - w)
        )
        for j in range(k, m + 1)
    )


def model_record(n, h, v=0.95, p=0.02, seed=109):
    """Synthetic quantum correlations for a software test, never lab data."""
    rng = Random(seed)
    x = []
    out = []
    for i in range(n):
        x.append(rng.randrange(2) if i < h else x[i - h] ^ int(rng.random() < p))
        a = rng.randrange(2)
        if reference(i):
            parity = x[i] ^ int(rng.random() < (1 - v) / 2)
            u, t = None, None
        else:
            u, t = rng.randrange(2), rng.randrange(2)
            parity = (u & (t ^ x[i])) ^ int(rng.random() < (1 - v / sqrt(2)) / 2)
        out.append((u, t, a, parity ^ a))
    return out


def read_rows(path):
    with open(path, encoding="utf8", newline="") as f:
        rows = csv.DictReader(f)
        out = []
        for idx, row in enumerate(rows):
            if int(row["trial"]) != idx:
                raise ValueError("non-contiguous trial clock")
            out.append(tuple(int(row[s]) if row[s] else None for s in ("u", "v", "a", "b")))
        return out


def main():
    parser = argparse.ArgumentParser(
        description="Score a predeclared CHSH run or print a synthetic example"
    )
    parser.add_argument(
        "--record", help="CSV with trial,u,v,a,b. Zero-based. u,v blank for reference slots."
    )
    parser.add_argument(
        "--export-demo", help="Write a synthetic record for testing the interface"
    )
    args = parser.parse_args()
    if args.record and args.export_demo:
        parser.error("choose only one mode")
    if args.record:
        rows = read_rows(args.record)
    else:
        print("Synthetic example, not experimental data.")
        rows = model_record(4096, 8)
        if args.export_demo:
            with open(args.export_demo, "x", encoding="utf8", newline="") as f:
                out = csv.writer(f, lineterminator="\n")
                out.writerow(["trial", "u", "v", "a", "b"])
                out.writerows((j, *r) for j, r in enumerate(rows))
    print("lag,targets,wins,critical_wins,S,adjusted_p,local_null_rejected")
    for row in analyze(rows):
        print(*row, sep=",")


if __name__ == "__main__":
    main()
