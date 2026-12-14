"""Rebuild the two supplementary illustrations for stored-block protocols."""

import os
import shutil
import subprocess
import sys
from math import log2
from pathlib import Path
from tempfile import TemporaryDirectory

BASE = Path(__file__).resolve().parent
sys.path.insert(0, str(BASE.parents[1] / "code"))
from make_figures import curve, out, point, rows


def selection(dst):
    data = rows("selection")
    lines = []
    for j, color in ((8, "red"), (4, "teal"), (2, "blue")):
        pts = [(4 + 18 * log2(int(r["m"])), 5 + 37 * log2(float(r[f"J{j}"]))) for r in data]
        lines.append(curve(pts, "trace," + color))
        for r, pt in zip(data, pts):
            m = int(r["m"])
            if m & (m - 1) == 0 and m >= 4 and (m >= 16 or j == 2) and (m != 64 or j != 8):
                style = {
                    2: "dot,fill=blue",
                    4: "dot,fill=teal",
                    8: "open,draw=red,minimum size=4pt",
                }[j]
                lines.append(r"\node[" + style + "] at " + point(*pt) + " {};\n")
    out(dst / "moment-curves.tex", lines)


def main():
    with TemporaryDirectory(prefix="selection-") as path:
        dst = Path(path)
        for p in BASE.glob("*.tex"):
            shutil.copyfile(p, dst / p.name)
        selection(dst)
        for f in ("stored_blocks", "selection_cost"):
            command = [
                "pdflatex",
                "-no-shell-escape",
                "-halt-on-error",
                "-interaction=nonstopmode",
                f + ".tex",
            ]
            run = subprocess.run(
                command,
                cwd=dst,
                capture_output=True,
                env=dict(os.environ, SOURCE_DATE_EPOCH="1797206400", FORCE_SOURCE_DATE="1"),
            )
            if run.returncode:
                raise RuntimeError(run.stdout.decode("utf8", "replace")[-2000:])
            shutil.copyfile(dst / (f + ".pdf"), BASE / (f + ".pdf"))
            print(f + ".pdf")


if __name__ == "__main__":
    main()
