"""Finite-circuit fault sensitivity. The samples are synthetic, not hardware data.

Models:
    ideal     ideal gates, 1% independent readout with nine votes
    flagged   each local entangler independently causes a flag; veto its packet
    silent    independent random nonidentity two-qubit Pauli after an entangler
No storage or one-qubit noise is included in this sensitivity calculation.
The analytic safety claim does not apply to silent entangling-gate faults.
"""

import argparse
import csv
from concurrent.futures import ProcessPoolExecutor
from math import sqrt
from pathlib import Path

from rolling import run

CASES = [
    ("ideal", 0.0),
    ("flagged", 1.0e-4),
    ("silent", 1.0e-5),
    ("silent", 1.0e-4),
    ("silent", 5.0e-4),
    ("silent", 1.0e-3),
]
BLOCK = 128


def piece(job):
    model, rate, start, stop = job
    hits = 0
    wrong = 0
    veto = 0
    total = 0
    service = 0
    gates = 0
    for trial in range(start, stop):
        out = run(
            seed=8730000 + trial,
            readout=0.01,
            copies=9,
            flagged=rate if model == "flagged" else 0.0,
            fault=rate if model == "silent" else 0.0,
        )
        failed = out["bad"] > 0
        wrong += failed
        veto += out["reported"] == 0
        hits += int(out["reported"] >= 160 and not failed)
        service += int(out["reported"] >= 96 and not failed)
        total += out["reported"]
        gates += out["two_qubit_per_node"]
    return hits, service, wrong, veto, total, gates


def interval(k, n):
    # Approximate 95% Wilson intervals. Never used in a finite certificate.
    z = 1.959963984540054
    p = k / n
    delta = z * sqrt((p * (1 - p) + z * z / (4 * n)) / n)
    den = 1 + z * z / n
    return [
        f"{max(0, min(1, (p + z * z / (2 * n) + sign * delta) / den)):.8f}" for sign in (-1, 1)
    ]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--runs", type=int, default=8192)
    parser.add_argument("--workers", type=int, default=2)
    parser.add_argument("--out", type=Path, default=Path("faults.csv"))
    args = parser.parse_args()
    n = args.runs
    if n <= 0:
        raise ValueError("runs must be positive")
    with (
        ProcessPoolExecutor(max_workers=args.workers) as pool,
        args.out.open("w", encoding="utf8", newline="") as f,
    ):
        writer = csv.writer(f, lineterminator="\n")
        writer.writerow(
            "mode rate runs G160_count G96_count H_count empty_count total_reported two_qubit_local_total G160_lo G160_hi H_lo H_hi".split()
        )
        for model, rate in CASES:
            pieces = pool.map(
                piece, [(model, rate, i, min(i + BLOCK, n)) for i in range(0, n, BLOCK)]
            )
            vals = [sum(c) for c in zip(*pieces)]
            result = (model, rate, n, *vals, *interval(vals[0], n), *interval(vals[2], n))
            writer.writerow(result)
            print(*result, flush=True)
            f.flush()


if __name__ == "__main__":
    main()
