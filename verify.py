#!/usr/bin/env python3
"""Check the frozen manifest and replay both Lean libraries together."""
import argparse
import json
import os
from pathlib import Path
import re
import runpy
import subprocess

ROOT = Path(__file__).resolve().parent
FROZEN = ROOT / "lean"
CHECKS = ROOT / ".lake" / "checks"
audit = runpy.run_path(str(FROZEN / "verify.py"))
env = audit["ENV"].copy()
check = audit["check"]


def pinned(path):
    packages = json.loads((path / "lake-manifest.json").read_text())["packages"]
    return {(p["name"], p["url"], p["rev"]) for p in packages if p["type"] == "git"}


def sources():
    audit["sources"]()
    check(pinned(ROOT) == pinned(FROZEN), "Different library revisions")
    check((ROOT / "lean-toolchain").read_bytes() == (FROZEN / "lean-toolchain").read_bytes(),
          "Different toolchains")
    check(not (ROOT / "lakefile.lean").exists(), "Unexpected alternative Lake configuration")
    files = {p.relative_to(ROOT).with_suffix("").as_posix().replace("/", "."): p
             for p in (ROOT / "Supplement").rglob("*.lean")}
    todo = ["Supplement"]
    visited = set()
    mathlib = set((FROZEN / "scripts/modules.txt").read_text().split())
    while todo:
        name = todo.pop()
        if name in visited:
            continue
        visited.add(name)
        path = ROOT / "Supplement.lean" if name == "Supplement" else files[name]
        for dep in re.findall(r"^import\s+([\w.]+)", path.read_text(), re.M):
            if dep.startswith("Supplement."):
                todo.append(dep)
            if dep.startswith("Mathlib."):
                mathlib.add(dep)
    check(visited == set(files) | {"Supplement"}, "Unimported files " + str(set(files) - visited))
    print(f"{len(files)} supplement modules, all imported", flush=True)
    return set(files), sorted(mathlib)


def logged(log, *cmd, extra_path=False):
    path = CHECKS / log
    print("Running", *cmd, flush=True)
    runtime = env.copy()
    if extra_path:
        runtime["LEAN_PATH"] = str(CHECKS)
    with path.open("w") as output:
        proc = subprocess.run(cmd, cwd=ROOT, env=runtime, stdout=output, stderr=subprocess.STDOUT)
    lines = path.read_text().splitlines()
    print("\n".join(lines[-(25 if proc.returncode else 6):]), flush=True)
    check(proc.returncode == 0, "Check diagnostics in " + str(path))
    return lines


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sources-only", action="store_true", help="No build or network access.")
    parser.add_argument("--fresh", action="store_true", help="Require both build directories empty.")
    parser.add_argument("--fetch", action="store_true", help="Fetch the pinned mathlib cache.")
    args = parser.parse_args()
    modules, cache = sources()
    if args.sources_only:
        return
    if args.fresh:
        for root in (ROOT, FROZEN):
            build = root / ".lake" / "build"
            check(not build.exists() or not any(build.iterdir()), "Expected a clean checkout")
    version = subprocess.check_output(["lean", "--version"], cwd=ROOT, env=env, text=True)
    print(version.strip(), flush=True)
    check(audit["REVISION"] in version, "Use the pinned Lean release")
    if args.fetch:
        subprocess.run(["lake", "exe", "cache", "get", *cache], cwd=FROZEN, env=env, check=True)
    if (FROZEN / ".lake" / "packages").is_dir():
        audit["dependencies"]()
    env["LAKE_NO_CACHE"] = "1"
    CHECKS.mkdir(parents=True, exist_ok=True)
    logged("build.log", "lake", "--wfail", "build", "Quasigroup", "Supplement")
    audit["dependencies"]()
    lean = ["lake", "env", "lean", "-DwarningAsError=true"]
    axes = logged("axis.log", *lean, "--run", "lean/checks/AxisPath.lean")
    check(axes[-len(audit["EXPECTED_AXIS"]):] == audit["EXPECTED_AXIS"], "Changed frozen path")
    axioms = logged("axioms.log", *lean, "checks/CombinedAxioms.lean")
    check("PATHS PASS three theorems, two searches and eight readers" in axioms,
          "Missing search or reader dependency check")
    seen = {line[7:] for line in axioms if line.startswith("SOURCE ")}
    check(seen == modules, "Compiled module inventory mismatch")
    count = 4754 + len(modules)
    check(any(line.startswith(f"AXIOMS PASS {count} modules,") for line in axioms),
          "Missing declaration audit")
    logged("replay-build.log", *lean, "-R", "lean/checks", "-o", str(CHECKS / "Replay.olean"),
           "lean/checks/Replay.lean")
    kernel = logged("kernel.log", *lean, "checks/CombinedReplay.lean", extra_path=True)
    check(any(re.fullmatch(rf"KERNEL PASS \d+ declarations in {count} modules", line)
              for line in kernel), "Incomplete replay")
    check(modules == sources()[0], "Changed inventory during verification")
    print("PASS. Conditional correctness and the specified counts only.", flush=True)


if __name__ == "__main__":
    main()
