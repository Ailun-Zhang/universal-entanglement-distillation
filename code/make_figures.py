"""Compile the six standalone vector figures from the published data."""

from __future__ import annotations

import argparse
import csv
import os
import shutil
import subprocess
from math import log2
from pathlib import Path
from tempfile import TemporaryDirectory

BASE = Path(__file__).resolve().parents[1]
FIG = BASE / "figures"
NAMES = ("fig1_memory", "fig2_register", "fig3_bell", "fig4_order", "figS1_yield", "figS2_cost")


def rows(stem):
    with (BASE / "data" / (stem + ".csv")).open(encoding="utf-8") as f:
        return list(csv.DictReader(f))


def point(x, y):
    return f"({x:.4f},{y:.4f})"


def curve(coords, style):
    return "\\draw[" + style + "] " + "--\n".join(point(x, y) for x, y in coords) + ";\n"


def out(path, seq):
    path.write_text("".join(seq), encoding="ascii")


def memory(dst):
    corr = rows("correlations")
    for label in ("independent", "delayed"):
        cells = []
        for row in corr:
            x = 3 * (int(row["t"]) - 1)
            y = 3 * (int(row["s"]) - 1)
            c = float(row[label])
            if not c:
                continue
            cells.append(
                r"\fill[blue!" + f"{100 * c:.4f}" + "] " + point(x, y) + " rectangle ++(3,3);\n"
            )
        out(dst / f"cells-{label}.tex", cells)


def feedback(dst):
    """Example frame-level policy trace. Reading its outcome incurs no extra test."""
    cmds = []
    history = [row for row in rows("trajectories") if row["case"] == "trigger"]
    assert [int(row["released"]) for row in history] == [182, 208, 208, 0]
    for i, r in enumerate(history):
        x = 142 + 101 * i
        code = "F" if r["rule"] == "lag" else "G"
        n = int(r["released"])
        c = "teal" if code == "F" else "blue"
        outcome = "gray" if n == 0 else "black"
        cmds.append(
            r"\node[font=\sml] at " + point(x, -11) + r" {frame $" + str(i + 1) + "$};\n"
        )
        # A row of paired sites enters a trapezoidal block-code symbol.
        for j in range(-3, 4):
            xx = x - 18 + 3.85 * j
            cmds.append(r"\fill[" + c + "] " + point(xx, -21) + " circle (.98pt);\n")
        cmds.append(
            r"\path[draw="
            + c
            + ",fill="
            + c
            + "!7,line width=.66pt] "
            + "--".join(
                point(xx, yy)
                for xx, yy in ((x - 32, -24), (x - 4, -24), (x - 10, -35), (x - 26, -35))
            )
            + "--cycle;\n"
        )
        cmds.append(
            r"\node["
            + c
            + r",font=\sml] at "
            + point(x - 18, -29.5)
            + r" {$\mathcal "
            + code
            + "$};\n"
        )
        cmds.append(
            r"\draw[flow,"
            + outcome
            + "] "
            + point(x - 3, -29)
            + "--"
            + point(x + 8, -29)
            + ";\n"
        )
        cmds.append(
            r"\node[" + outcome + "] at " + point(x + 19, -29) + " {$" + str(n) + "$};\n"
        )
        cmds.append(
            r"\draw[flow,"
            + outcome
            + "] "
            + point(x + 21, -35)
            + " .. controls "
            + point(x + 24, -40)
            + " and "
            + point(x + 28, -44)
            + " .. "
            + point(x + 36, -44)
            + ";\n"
        )
        cmds.append(
            r"\draw[flow,gray] "
            + point(x - 36, -44)
            + " .. controls "
            + point(x - 30, -44)
            + " and "
            + point(x - 25, -41)
            + " .. "
            + point(x - 22, -36)
            + ";\n"
        )
        cmds.append(
            r"\node[font=\sml] at "
            + point(x - 50.5, -45)
            + f" {{{float(r['fast_probability']):.3f}}};\n"
        )
        if i == 3:
            # A zero final reward leaves grid-aligned normalized weights unchanged
            # only up to one grid unit. Reproduce the update from the actual data.
            from fractions import Fraction

            from online import Clock, law, update

            clock = Clock.default(4096)
            w = [1] * clock.J
            for item in history[1:]:
                w = update(clock, w, int(item["chosen"]), int(item["released"]), True)
            a = law(clock, w)
            nxt = Fraction(sum(a[::2]), sum(a))
            cmds.append(
                r"\node[font=\sml] at " + point(x + 50.5, -45) + f" {{{float(nxt):.3f}}};\n"
            )
    out(dst / "feedback.tex", cmds)


def bell(dst):
    from math import sqrt

    lines = []
    base = 60 * (sqrt(2) * 0.95 - 1.15)
    peak = 60 * (sqrt(2) * 0.95 * (1 + 0.95 * 0.96) - 1.15)
    for h in range(1, 15):
        if h == 8:
            lines.append(curve([(112, base), (112, peak)], "red,trace"))
        opts = (
            "dot,fill=red,minimum size=5pt" if h == 8 else "open,draw=blue,minimum size=4.1pt"
        )
        lines.append(
            r"\node["
            + opts
            + "] at "
            + point(14.5 * h - 4, peak if h == 8 else base)
            + " {};\n"
        )
    out(dst / "score.tex", lines)
    pts = [
        (340 * (float(r["visibility"]) - 0.8), 33 * float(r["N4096"])) for r in rows("power")
    ]
    lines = [
        curve(pts, "blue,curve"),
        curve([(51, 0), (51, 32.8)], "gray,guide"),
        r"\node[dot,fill=red] at (51,32.8) {};" + "\n",
    ]
    out(dst / "power.tex", lines)


def order(dst):
    data = rows("erasure")
    X = lambda w: 104 + 0.325 * (w - 512)

    def pts(key, lo, hi):
        return [(X(i), 4850 * float(data[i][key])) for i in range(lo, hi + 1)]

    key = "retained_order_count_law"
    a, b = 434, 590
    items = []
    for x, y in [(192, a), (b, 832)]:
        items.append(
            r"\fill[blue!20] "
            + point(X(x), 0)
            + "--"
            + "--\n".join(point(i, j) for i, j in pts(key, x, y))
            + "--"
            + point(X(y), 0)
            + "--cycle;\n"
        )
    items.append(curve(pts(key, 192, 832), "blue,trace"))
    items.append(curve(pts("independent_count_law", 400, 624), "red,trace"))
    for i in (a, b):
        items.append(curve([(X(i), 0.4), (X(i), 36)], "teal,guide"))
    out(dst / "weights.tex", items)
    vals = [int(r["achieved"]) for r in rows("contamination") if r["decoder"] == "veto_2"]
    assert vals == list(range(799, 807))
    dots = [(4 + 6.8 * i, 4 + 5 * (v - 799)) for i, v in enumerate(vals)]
    out(
        dst / "robust.tex",
        [curve(dots, "teal!70,guide")]
        + [
            r"\node[dot,fill=teal,minimum size=3pt] at " + point(x, y) + " {};\n"
            for x, y in dots
        ],
    )


def length(dst):
    data = rows("lengths")
    columns = ("achievable", "upper")
    symbols = [r for r in data if int(r["N"]) & (int(r["N"]) - 1) == 0]

    def xy(row, name):
        n = int(row["N"])
        return (4 + 19.5 * (log2(n) - 4), 142 * int(row[name]) / n)

    # Both curves are drawn at the tabulated lengths, with straight joins.
    lines = [
        r"\fill[blue!9] "
        + "--\n".join(
            point(*xy(r, key))
            for key, data_order in zip(columns, (data, reversed(data)))
            for r in data_order
        )
        + "--cycle;\n"
    ]
    for key, col in zip(columns, ("blue", "red")):
        lines.append(curve([xy(r, key) for r in data], "curve," + col))
    for key, style in (
        ("upper", "open,draw=red,minimum size=5.1pt"),
        ("achievable", "dot,fill=blue,minimum size=3.6pt"),
    ):
        for r in symbols:
            lines.append(r"\node[" + style + "] at " + point(*xy(r, key)) + " {};\n")
    out(dst / "length-curves.tex", lines)
    gap = [
        (3 + 9 * (log2(int(r["N"])) - 6), 2.5 * int(r["gap"]) - 20)
        for r in symbols
        if int(r["N"]) >= 64
    ]
    lines = [curve(gap, "line width=.6pt")]
    for x, y in gap:
        lines.append(r"\fill " + point(x, y) + " circle (1.64pt);\n")
    out(dst / "length-gap.tex", lines)


def adaptation(dst):
    """Exact fixed-lag loss markers and the two asymptotic expressions."""
    from delay import rate

    delta = rate(1 / 50) - rate(1 / 5)
    data = rows("minimax")
    fixed, unknown = [], []
    for i in range(97):
        n = 256 * 2 ** (i / 16)
        x = 7 + 32 * i / 16
        fixed.append((x, 5.85 * (log2(delta * (n - 8) / 2) - 5)))
        unknown.append((x, 5.85 * (log2(delta * n * (n - 1) / 4) - 5)))
    seq = [
        curve(fixed, "guide,blue,line width=.9pt"),
        curve(unknown, "guide,red,line width=1pt"),
    ]
    for r in data:
        n = int(r["N"])
        assert r["lower"] == r["upper"]
        x, y = 7 + 32 * (log2(n) - 8), 5.85 * (int(r["lower"]) - 5)
        seq.append(r"\node[dot,fill=blue,minimum size=4.6pt] at " + point(x, y) + " {};\n")
        if n == 1024:
            seq.append(r"\draw[line width=.95pt] " + point(x, y) + " circle (4.1pt);\n")
    out(dst / "loss-curves.tex", seq)


def make(indices=(1, 2, 3, 4, 5, 6)):
    env = dict(os.environ, SOURCE_DATE_EPOCH="1704067200", FORCE_SOURCE_DATE="1")
    with TemporaryDirectory(prefix="stationary-figures-") as tmp:
        dst = Path(tmp)
        for src in (FIG / "src").glob("*.tex"):
            shutil.copyfile(src, dst / src.name)
        if 1 in indices:
            memory(dst)
        if 2 in indices:
            feedback(dst)
        if 3 in indices:
            bell(dst)
        if 4 in indices:
            order(dst)
        if 5 in indices:
            length(dst)
        if 6 in indices:
            adaptation(dst)
        for idx in indices:
            stem = NAMES[idx - 1]
            p = subprocess.run(
                [
                    "pdflatex",
                    "-no-shell-escape",
                    "-interaction=nonstopmode",
                    "-halt-on-error",
                    stem + ".tex",
                ],
                cwd=dst,
                check=False,
                env=env,
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
            )
            if p.returncode:
                raise RuntimeError(p.stdout.decode("utf-8", "replace")[-2200:])
            shutil.copyfile(dst / (stem + ".pdf"), FIG / (stem + ".pdf"))
            print(stem + ".pdf")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("numbers", nargs="*", type=int)
    args = parser.parse_args()
    if any(i not in range(1, 7) for i in args.numbers):
        parser.error(
            "Choose figure numbers from 1 to 6 (5 and 6 are the two panels of Fig. S1)."
        )
    make(args.numbers or (1, 2, 3, 4, 5, 6))
