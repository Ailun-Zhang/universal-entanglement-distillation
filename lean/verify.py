"""Rebuild the finite certificates, audit their axioms and replay the proof export.

Python 3.10+ and the pinned official Lean toolchain are required. Run with
--cache on a fresh machine to fetch the Mathlib objects needed by the project.
All generated files are confined to .lake/. See README.md for the hypotheses.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parent
RESULT = ROOT / ".lake" / "replay"
LIB = "UniversalDistillation"
LEAN = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
MATHLIB = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
CHECKERS = ("leanchecker", "leanchecker-paranoid", "nanoda_bin", "con-leche", "con-ron")


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def write_json(path, report):
    path.write_text(json.dumps(report, indent=2, ensure_ascii=False) + "\n",
                    encoding="utf-8", newline="\n")


def sources():
    """Normalize text line endings so a Windows checkout gives the same hashes."""
    paths = [ROOT / name for name in (
        "lean-toolchain", "lake-manifest.json", "lakefile.toml", "verify.py",
        "Audit.lean", LIB + ".lean",
    )] + sorted((ROOT / LIB).glob("*.lean"))
    return {p.relative_to(ROOT).as_posix(): hashlib.sha256(
        p.read_text(encoding="utf-8").encode("utf-8")).hexdigest() for p in paths}


def run(args, *, cwd=ROOT, stdout=subprocess.PIPE, include_stderr=False):
    result = subprocess.run(args, cwd=cwd, stdin=subprocess.DEVNULL, stdout=stdout,
                            stderr=subprocess.PIPE, check=False)
    out = (result.stdout or b"").decode("utf-8", errors="replace")
    err = result.stderr.decode("utf-8", errors="replace")
    if result.returncode:
        raise RuntimeError(f"{args[0]} failed ({result.returncode})\n{out[-3000:]}\n{err[-3000:]}")
    return out + err if include_stderr else out


def lock(packages):
    manifest = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf-8"))
    revisions = {p["name"]: p["rev"] for p in manifest["packages"]}
    require(revisions["mathlib"] == MATHLIB, "Unexpected Mathlib revision")
    dirs = {name: ROOT / manifest["packagesDir"] / name for name in revisions}
    if packages:
        overrides = json.loads(packages.read_text(encoding="utf-8"))
        for entry in overrides["packages"]:
            require(entry["type"] == "path" and entry["name"] in dirs,
                    "Only local path overrides of pinned dependencies are supported")
            dirs[entry["name"]] = Path(entry["dir"]).resolve()
    for name, rev in revisions.items():
        git = ["git", "--no-optional-locks", "-C", str(dirs[name])]
        got = run(git + ["rev-parse", "HEAD"]).strip()
        require(got == rev, f"{name} is at {got}, expected {rev}")
        dirty = run(git + ["status", "--porcelain", "--untracked-files=no"]).strip()
        require(not dirty, f"Modified tracked files in {name}")
    return revisions


def audit_targets():
    listing = (ROOT / "Audit.lean").read_text(encoding="utf-8")
    targets = re.findall(r"^#print axioms (UniversalDistillation\.\S+)$", listing, re.M)
    declared = []
    deps = set()
    for src in sorted((ROOT / LIB).glob("*.lean")):
        code = src.read_text(encoding="utf-8")
        require(not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|"
                              r"run_tac|extern)\b", code), f"Unexpected proof shortcut in {src.name}")
        namespaces = re.findall(r"^namespace (\S+)$", code, re.M)
        names = re.findall(r"^(?:@\[[^\]]+\] )?(?:lemma|theorem) (\S+)", code, re.M)
        declared.extend(".".join([*namespaces, name]) for name in names)
        deps.update(re.findall(r"^public import (Mathlib\.\S+)$", code, re.M))
    require(targets and sorted(declared) == sorted(targets) and len(set(targets)) == len(targets),
            "Audit.lean and public theorem declarations disagree")
    return targets, sorted(deps)


def audit_axioms(log, targets):
    seen = dict(re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", log))
    for target in re.findall(r"'([^']+)' does not depend on any axioms", log):
        seen[target] = ""
    require(set(seen) == set(targets), "Incomplete axiom output")
    groups = {}
    for target in targets:
        used = {s.strip() for s in seen[target].split(",") if s.strip()}
        require(used <= ALLOWED, f"Extra axiom in {target}: {used - ALLOWED}")
        groups.setdefault(", ".join(sorted(used)), []).append(target)
    return groups


def audit_export(path, targets):
    """Check theorem coverage and the exported axioms independently of checker output."""
    names = {0: ""}
    theorems, axioms = set(), set()
    meta = {}
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for line in stream:
            digest.update(line)
            if not line.startswith((b'{"in":', b'{"thm":', b'{"axiom":', b'{"meta":')):
                continue
            obj = json.loads(line)
            if "meta" in obj:
                meta = obj["meta"]
            if "in" in obj:
                part = obj.get("str", obj.get("num", {}))
                prefix = names[part.get("pre", 0)]
                name = str(part.get("str", part.get("num", "")))
                names[obj["in"]] = prefix + "." + name if prefix else name
            if "thm" in obj:
                theorems.add(names[obj["thm"]["name"]])
            if "axiom" in obj:
                axioms.add(names[obj["axiom"]["name"]])
    require(meta.get("lean", {}).get("githash") == LEAN, "Wrong exporter toolchain")
    require(axioms <= ALLOWED, f"Unexpected exported axioms: {axioms - ALLOWED}")
    require(set(targets) <= theorems, f"Missing exported theorems: {set(targets) - theorems}")
    return {"metadata": meta, "bytes": path.stat().st_size, "sha256": digest.hexdigest(),
            "named_theorems": len(theorems), "axioms": sorted(axioms)}


def replay(prefix, export):
    write_json(RESULT / "nanoda.json", {
        "export_file_path": export.name,
        "permitted_axioms": sorted(ALLOWED),
        "unpermitted_axiom_hard_error": True,
        "nat_extension": True,
        "string_extension": True,
        "print_success_message": True,
        "pp_to_stdout": True,
    })
    reports = {}
    for name in CHECKERS:
        executable = prefix / "bin" / (name + (".exe" if os.name == "nt" else ""))
        require(executable.is_file(), f"Missing {name} in pinned toolchain. See --basic.")
        if name.startswith("leanchecker"):
            args, pattern = ["--from-export", export.name], r"(?m)^.*accepts the solution.*$"
        elif name == "nanoda_bin":
            args, pattern = ["nanoda.json"], r"Checked \d+ declarations with no errors"
        else:
            args, pattern = ["--verified", "--jobs=2", export.name], r"accepted \d+ declarations \(--verified\)"
        print(f"Replaying with {name}", flush=True)
        text = run([str(executable), *args], cwd=RESULT, include_stderr=True)
        (RESULT / (name + ".log")).write_text(text, encoding="utf-8")
        found = re.search(pattern, text)
        require(found, f"Missing success signal from {name}\n{text[-1000:]}")
        reports[name] = {"arguments": args, "result": found.group(0).strip()}
    return reports


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache", action="store_true", help="Fetch the imported Mathlib modules")
    parser.add_argument("--basic", action="store_true", help="Build and audit without export or replay")
    parser.add_argument("--packages", type=Path, help="Lake path overrides for offline pinned checkouts")
    opts = parser.parse_args()
    if opts.cache and opts.packages:
        parser.error("Use either --cache or --packages")
    os.environ.setdefault("LEAN_NUM_THREADS", "2")
    os.environ.setdefault("RAYON_NUM_THREADS", "2")
    os.environ["LEAN_PATH"] = ""
    os.environ["GIT_TERMINAL_PROMPT"] = "0"
    begin = sources()
    targets, imports = audit_targets()
    require(run(["lean", "--githash"]).strip() == LEAN, "Wrong Lean compiler")
    lake = ["lake"]
    if opts.packages:
        lock(opts.packages)
        lake.append("--packages=" + str(opts.packages.resolve()))
    if opts.cache:
        print("Requesting the imported Mathlib modules", flush=True)
        run(lake + ["exe", "cache", "get", *imports], stdout=None)
    print(f"Building {LIB} with {len(targets)} audited roots", flush=True)
    run(lake + ["--no-cache", "--fail-fast", "--wfail", "build"], stdout=None)
    revisions = lock(opts.packages)
    RESULT.mkdir(parents=True, exist_ok=True)
    log = run(lake + ["env", "lean", "-DwarningAsError=true", "Audit.lean"])
    (RESULT / "axioms.log").write_text(log, encoding="utf-8")
    groups = audit_axioms(log, targets)
    report = {"lean_git": LEAN, "dependencies": revisions, "sha256_utf8_lf": begin,
              "target_count": len(targets), "targets_by_axioms": groups}
    print(f"Audited the axioms of {len(targets)} theorems", flush=True)
    if not opts.basic:
        prefix = Path(run(["lean", "--print-prefix"]).strip())
        export = RESULT / "proof.ndjson"
        with export.open("wb") as fd:
            run(lake + ["env", "leanexport", LIB, "--", *targets], stdout=fd)
        report["export"] = audit_export(export, targets)
        report["replay"] = replay(prefix, export)
    require(sources() == begin, "A source file changed during verification")
    result = RESULT / ("basic.json" if opts.basic else "report.json")
    write_json(result, report)
    print("Passed. Report in", result.relative_to(ROOT).as_posix(), flush=True)


if __name__ == "__main__":
    main()
