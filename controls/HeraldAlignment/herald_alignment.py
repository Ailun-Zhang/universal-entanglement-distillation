#!/usr/bin/env python3
"""Record-alignment control on two archived event-ready Bell-test runs.

Python 3.10+ standard library only. No artificial trials, data resampling, or
random numbers. No networking unless --download is explicitly requested.
See README.md for the measurement convention, scope and original sources.

Data: Rosenfeld et al., https://doi.org/10.5281/zenodo.22936124
Experiment: Rosenfeld et al., https://doi.org/10.1103/PhysRevLett.119.010402
Supplement: https://arxiv.org/abs/1611.04604v2 (Tables S8--S11).
"""
from __future__ import annotations

import argparse
import csv
import hashlib
import io
import json
import statistics
import urllib.request
import zipfile
from collections import Counter
from dataclasses import dataclass
from datetime import datetime, timezone
from decimal import Decimal, localcontext
from fractions import Fraction
from pathlib import Path

SOURCE = "https://zenodo.org/records/22936124/files/"
START = 14
# The record reports MD5. SHA-256 additionally identifies the files used here.
RUNS = {
    "2016-04-15": (
        "53544819317d4dcfbe5c63e039a8aa38",
        "da9e1125034e5e61a177ae1796f6362ab312bbfbc5947aeec0b09a85e67b8656",
    ),
    "2016-06-14": (
        "030ce1a0c6c6cc7f1107e1cd608cce77",
        "b24fb1693dfd14bc4d2b05df6bb23a53fc1e77b3d932c67668c2b7b9515bd84a",
    ),
}
# Published rows in order of herald (+ then -), Alice setting (0,1),
# Bob setting (0,1). Outcome columns are ++,+-,-+,--, with archive 1 first.
TABLES = {
    "2016-04-15": (
        (154,483,471,135), (135,471,507,107),
        (134,499,513,117), (489,160,182,443),
        (168,443,536,149), (122,492,510,117),
        (535,115,128,461), (172,439,483,130),
    ),
    "2016-06-14": (
        (118,483,510,146), (144,482,450,185),
        (161,441,427,173), (506,158,127,489),
        (133,533,537,105), (162,466,410,207),
        (431,159,160,454), (104,523,484,132),
    ),
}
PUBLISHED_WINS = {"2016-04-15": (3876,3899), "2016-06-14": (3788,3838)}


def require(ok: bool, message: str) -> None:
    if not ok:
        raise ValueError(message)


def fixed(value, digits=10, root_two=False):
    val = Fraction(value)
    with localcontext() as ctx:
        ctx.prec = 40
        x = Decimal(val.numerator) / Decimal(val.denominator)
        if root_two:
            x *= Decimal(2).sqrt()
        return format(x, f".{digits}f")


def utc(ms):
    sec, rem = divmod(ms, 1000)
    return datetime.fromtimestamp(sec, timezone.utc).strftime("%Y-%m-%dT%H:%M:%S") + f".{rem:03d}Z"


@dataclass(frozen=True)
class Row:
    ms: int
    herald: int
    a: int
    b: int
    x: int
    y: int

    def sign(self, tag: int) -> int:
        product = 1 if self.x == self.y else -1
        return -product if self.a == 0 else tag * (2*self.b-1) * product


def archive_bytes(folder: Path, run: str, download: bool) -> bytes:
    filename = f"Bell_{run}.zip"
    path = folder / filename
    from_source = not path.exists()
    if from_source:
        if not download:
            raise FileNotFoundError(
                f"Missing {filename}. Supply the archive in --data or pass --download."
            )
        request = urllib.request.Request(
            SOURCE + filename + "?download=1",
            headers={"User-Agent": "PublicBellDataReanalysis/1.0"},
        )
        with urllib.request.urlopen(request, timeout=60) as response:
            data = response.read(2_000_001)
        require(len(data) <= 2_000_000, "Unexpected archive size")
    else:
        data = path.read_bytes()
    md5, sha256 = RUNS[run]
    require(hashlib.sha256(data).hexdigest() == sha256, f"SHA-256 mismatch for {filename}")
    require(hashlib.md5(data, usedforsecurity=False).hexdigest() == md5,
            f"Repository checksum mismatch for {filename}")
    if from_source:
        folder.mkdir(parents=True, exist_ok=True)
        with path.open("xb") as fp:
            fp.write(data)
    return data


def load_run(folder, run, download):
    data = archive_bytes(folder, run, download)
    with zipfile.ZipFile(io.BytesIO(data)) as archive:
        require(archive.testzip() is None, "Archive CRC check failed")
        def rows(suffix, delimiter):
            names = [nm for nm in archive.namelist() if nm.endswith(suffix)]
            require(len(names) == 1, f"Unexpected archive layout for {suffix}")
            lines = archive.read(names[0]).decode("latin-1").splitlines()
            return list(csv.reader(lines, delimiter=delimiter))[1:]

        lab1, lab2 = rows("_lab_1.csv", ";"), rows("_lab_2.csv", ";")
        pairs = rows("_pairs.csv", "\t")
    results = []
    max_offset = 0
    seen_a, seen_b = set(), set()
    for t, state, a, x, b, y, i, j in pairs:
        t, a, x, b, y, i, j = map(int, (t, a, x, b, y, i, j))
        require(state in ("Psi+", "Psi-"), "Unknown Bell preparation")
        require({a, x, b, y} <= {0, 1}, "Nonbinary measurement")
        require(0 <= i < len(lab1) and 0 <= j < len(lab2), "Bad source index")
        require(i not in seen_a and j not in seen_b, "Reused lab record")
        seen_a.add(i)
        seen_b.add(j)
        left, right = lab1[i], lab2[j]
        require(int(left[0]) == t and left[4] == state, "Timestamp or tag mismatch")
        require(left[5].strip() == "no" and right[4].strip() == "no", "Excluded event")
        require(list(map(int, left[1:3] + right[1:3])) == [a,x,b,y], "Outcome mismatch")
        max_offset = max(max_offset, abs(int(right[0])-t))
        require(not results or results[-1].ms < t, "Nonchronological accepted records")
        results.append(Row(t, 1 if state == "Psi+" else -1, a, b, x, y))
    require(max_offset <= 100, "Paired clocks outside the archive's tolerance")
    return results, {"lab1_records": len(lab1), "lab2_records": len(lab2),
                     "max_lab_clock_offset_ms": max_offset}


def validate_publication(run, data):
    # This reproduces the original per-herald stopping convention, separately
    # from the full valid sequence used in the offset analysis.
    counts = Counter()
    groups = Counter()
    wins = Counter()
    prefix = []
    for x in data:
        if groups[x.herald] == 5000:
            continue
        groups[x.herald] += 1
        counts[x.herald, x.a, x.b, x.x, x.y] += 1
        wins[x.herald] += (x.sign(x.herald) == 1)
        prefix.append(x)
    require(groups[1] == groups[-1] == 5000, "Cannot reconstruct published quotas")
    checks = []
    for tag in [1, -1]:
        for a in [0,1]:
            for b in [0,1]:
                observed = tuple(counts[tag,a,b,x,y] for x in (1,0) for y in (1,0))
                ref = TABLES[run][len(checks)]
                require(observed == ref, f"Published row does not match: {run} {tag,a,b}")
                checks.append({"run": run, "herald": "Psi+" if tag==1 else "Psi-",
                               "a": a, "b": b, "n11": observed[0], "n10": observed[1],
                               "n01": observed[2], "n00": observed[3],
                               "matches_paper": True})
    require((wins[1], wins[-1]) == PUBLISHED_WINS[run], "Published wins do not match")
    return checks, prefix


def offsets(run, xs, scope):
    rows = []
    n = len(xs) - START
    for h in range(START+1):
        total = transverse = longitudinal = nx = 0
        gaps = []
        for t in range(START,len(xs)):
            here, earlier = xs[t], xs[t-h]
            c = here.sign(earlier.herald)
            total += c
            gaps.append(here.ms-earlier.ms)
            if here.a == 1:
                transverse += c
                nx += 1
            else:
                longitudinal += c
        nz = n - nx
        wins = (n+total)//2
        rows.append({
            "run": run, "scope": scope, "offset_events": h, "targets": n,
            "wins": wins, "score_sum": total, "game_S": fixed(Fraction(4*total,n)),
            "n_transverse": nx, "sum_transverse": transverse,
            "X_projected": fixed(Fraction(transverse,nx), root_two=True),
            "n_longitudinal": nz, "sum_longitudinal": longitudinal,
            "Z_projected": fixed(Fraction(longitudinal,nz), root_two=True),
            "median_gap_seconds": fixed(Fraction(statistics.median(gaps))/1000,4),
        })
    for key in ("targets","n_transverse","n_longitudinal","sum_longitudinal"):
        require(len({r[key] for r in rows}) == 1, f"Changed target set: {key}")
    return rows

def null_moments(sums, sizes, pairs, paths):
    """First and second moments of a sum of edge products, conditional on
    the signs in each stratum. Sampling is without replacement. No simulation.
    """
    from math import comb
    by_cell = {}
    for g, n in sizes.items():
        require(n >= 4, "Not enough observations for the moment formula")
        npos, nneg = (n+sums[g])//2, (n-sums[g])//2
        for k in range(1,5):
            top = sum((-1)**i * comb(nneg,i) * comb(npos,k-i) for i in range(k+1))
            by_cell[g,k] = Fraction(top,comb(n,k))
    def distinct(*labels):
        value = Fraction(1)
        for g, k in Counter(labels).items():
            value *= by_cell[g,k]
        return value
    first = sum(n*distinct(*e) for e,n in pairs.items())
    # Begin with all ordered edge pairs and treat all four sites as distinct.
    second = sum(n*m*distinct(*e,*f) for e,n in pairs.items() for f,m in pairs.items())
    # Each diagonal product squares to one.
    second += sum(n*(1-distinct(*e,*e)) for e,n in pairs.items())
    # Any other overlapping pair consists of two consecutive edges of lag h.
    # The middle sign appears twice and cancels. Count both edge orders.
    second += 2*sum(n*(distinct(i,k)-distinct(i,j,j,k)) for (i,j,k),n in paths.items())
    return first, second-first*first


def fixed_root(value):
    value = Fraction(value)
    with localcontext() as ctx:
        ctx.prec = 40
        return format((Decimal(value.numerator)/Decimal(value.denominator)).sqrt(), ".10f")


def temporal_products(run, xs):
    # Descriptive two-time statistic with no displaced heralds.
    # Baseline is the analytic expectation for within-stratum sign permutations.
    def key(r):
        return r.herald, r.b
    xonly = [x for x in xs if x.a==1]
    sums = Counter()
    sizes = Counter()
    for x in xonly:
        sums[key(x)] += x.sign(x.herald)
        sizes[key(x)] += 1
    avg = {g:Fraction(sums[g],sizes[g]) for g in sizes}
    baseline = {(g,g2): (avg[g]*avg[g2] if g!=g2 else
                 avg[g]**2-(1-avg[g]**2)/(sizes[g]-1)) for g in sizes for g2 in sizes}
    rows = []
    for h in range(1,START+1):
        products = 0
        strata = Counter()
        gaps = []
        for earlier,later in zip(xs, xs[h:]):
            if earlier.a != 1 or later.a != 1:
                continue
            products += earlier.sign(earlier.herald)*later.sign(later.herald)
            strata[key(earlier), key(later)] += 1
            gaps.append(later.ms-earlier.ms)
        n = len(gaps)
        paths = Counter((key(a),key(b),key(c)) for a,b,c in zip(xs,xs[h:],xs[2*h:])
                        if a.a == b.a == c.a == 1)
        m1, var = null_moments(sums, sizes, strata, paths)
        real = Fraction(2*products,n)
        null = sum(2*baseline[k]*v for k,v in strata.items())/n
        require(null==2*m1/n and var>0, "Inconsistent conditional moments")
        sd2 = 4*var/(n*n)
        rows.append({"run": run, "lag_events": h, "n": n, "product_sum": products,
                     "projected_product": fixed(real), "conditional_order_baseline": fixed(null),
                     "difference": fixed(real-null), "conditional_order_sd":fixed_root(sd2),
                     "median_gap_seconds": fixed(Fraction(statistics.median(gaps))/1000,4)})
    return rows


def save_csv(path, rows):
    with path.open("w", encoding="utf-8", newline="") as fp:
        writer = csv.DictWriter(fp, fieldnames=tuple(rows[0]), lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--data", type=Path, default=Path("data"),
                     help="Folder with unmodified Bell_2016-04-15.zip and Bell_2016-06-14.zip")
    cli.add_argument("--output", type=Path, default=Path("results"))
    cli.add_argument("--download", action="store_true",
                     help="Retrieve missing archives from the authors' public Zenodo record")
    args = cli.parse_args()
    checks, main_rows, prefix_rows, temporal, summaries = [], [], [], [], []
    for run in RUNS:
        valid, meta = load_run(args.data, run, args.download)
        cells, prefix = validate_publication(run, valid)
        checks.extend(cells)
        aligned = offsets(run,valid,"all valid")
        main_rows.extend(aligned)
        prefix_rows.extend(offsets(run,prefix,"publication subset"))
        temporal.extend(temporal_products(run, valid))
        quota = PUBLISHED_WINS[run]
        summaries.append({
            "run": run, "zip": f"Bell_{run}.zip", "md5": RUNS[run][0],
            "sha256": RUNS[run][1], **meta, "accepted_events":len(valid),
            "first_accepted_utc":utc(valid[0].ms), "last_accepted_utc":utc(valid[-1].ms),
            "published_subset":len(prefix), "published_cells_reproduced":32,
            "published_wins_Psi_plus":quota[0],"published_wins_Psi_minus":quota[1],
            "published_wins_both":sum(quota),
            "published_subset_game_score":fixed(8*Fraction(sum(quota),len(prefix))-4),
            "aligned_S":aligned[0]["game_S"], "previous_S":aligned[1]["game_S"],
            "max_previous_S":max(aligned[1:],key=lambda r:r["score_sum"])["game_S"],
            "max_previous_offset":max(aligned[1:],key=lambda r:r["score_sum"])["offset_events"],
        })
        print(run, "accepted", len(valid), "paper wins", sum(quota),
              "aligned", aligned[0]["game_S"], "one earlier", aligned[1]["game_S"])
    args.output.mkdir(parents=True, exist_ok=True)
    save_csv(args.output/"published_counts.csv",checks)
    save_csv(args.output/"alignment.csv",main_rows)
    save_csv(args.output/"subset_sensitivity.csv",prefix_rows)
    save_csv(args.output/"temporal_products.csv",temporal)
    summary = {
        "data_doi":"10.5281/zenodo.22936124",
        "article_doi":"10.1103/PhysRevLett.119.010402",
        "supplement_checked":"arXiv:1611.04604v2, Tables S8 to S11",
        "max_offset":START,"runs":summaries,
    }
    with (args.output/"summary.json").open("w",encoding="utf8",newline="\n") as fp:
        fp.write(json.dumps(summary,indent=2,sort_keys=True)+"\n")
    print("All 64 published outcome cells reproduced.")


if __name__ == "__main__":
    main()
