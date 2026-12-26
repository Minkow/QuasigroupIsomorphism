#!/usr/bin/env python3
"""Check both source manifests and replay both Lean libraries together."""
import argparse
import json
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
digest = audit["digest"]
MANIFEST = ROOT / "SUPPLEMENT.sha256"


def inventory():
    """Collect every supplement proof, checker and build input outside the frozen manifest."""
    files = {ROOT / name for name in ("lean-toolchain", "lakefile.toml", "lake-manifest.json",
                                      "Supplement.lean", "verify.py", "lean/verify.py")}
    files.update((ROOT / "checks").rglob("*.lean"))
    files.update((ROOT / "Supplement").rglob("*.lean"))
    names = sorted(p.relative_to(ROOT).as_posix() for p in files)
    return "".join(f"{digest(ROOT / name)}  {name}\n" for name in names)


def pinned(path):
    packages = json.loads((path / "lake-manifest.json").read_text())["packages"]
    return {(p["name"], p["url"], p["rev"]) for p in packages if p["type"] == "git"}


def sources():
    audit["sources"]()
    check(MANIFEST.is_file() and MANIFEST.read_bytes() == inventory().encode("utf-8"),
          "Supplement input mismatch. Compare python3 verify.py --print-manifest with SUPPLEMENT.sha256")
    fingerprint = digest(MANIFEST)
    print("Supplement manifest SHA-256", fingerprint, flush=True)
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
    return set(files), sorted(mathlib), fingerprint


def logged(log, *cmd, extra_path=False):
    path = CHECKS / log
    print("Running", *cmd, flush=True)
    runtime = env.copy()
    if extra_path:
        runtime["LEAN_PATH"] = str(CHECKS)
    with path.open("w") as output:
        proc = subprocess.run(cmd, cwd=ROOT, env=runtime, stdout=output, stderr=subprocess.STDOUT)
    contents = path.read_text()
    lines = contents.splitlines()
    print("\n".join(lines[-(25 if proc.returncode else 6):]), flush=True)
    check(proc.returncode == 0 and not re.search(
        r"PANIC|uncaught exception|(?:^|\s)(?:warning|error):", contents, re.M),
        "Check diagnostics in " + str(path))
    return lines


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sources-only", action="store_true", help="No build or network access.")
    parser.add_argument("--fresh", action="store_true", help="Require both build directories empty.")
    parser.add_argument("--fetch", action="store_true", help="Fetch the pinned mathlib cache.")
    parser.add_argument("--print-manifest", action="store_true",
                        help="Print supplement input hashes for a source diff without running Lean.")
    args = parser.parse_args()
    if args.print_manifest:
        print(inventory(), end="")
        return
    modules, cache, fingerprint = sources()
    if args.sources_only:
        return
    if args.fresh:
        for root in (ROOT, FROZEN):
            build = root / ".lake" / "build"
            check(not build.exists() or not any(build.iterdir()), "Expected a clean checkout")
    version = subprocess.check_output(["lean", "--version"], cwd=ROOT, env=env, text=True)
    print(version.strip(), flush=True)
    check("version 4.24.0," in version and audit["REVISION"] in version, "Use the pinned Lean release")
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
    inputs = "INPUTS PASS permutation pair schreier nonalternating"
    check(inputs in axioms, "Missing finite-group input audit")
    print(inputs, flush=True)
    check("PATHS PASS polar actions and outer groups from dimension 11, generation from dimension 17 and intrinsic orders in every classical dimension, sharp normalizer threshold, projective scalar counts, all-rank linear orders, generation and outer groups, projective element orders, linear degrees and orders, numerical reduction, classical orders, primitive reduction, alternating, linear and polar representations, linear and polar generation, outer groups, normalizer, recognition, realization, six search results, readers, array checks and stored color ranks"
          in axioms, "Missing group, representation, search or reader dependency check")
    seen = {line[7:] for line in axioms if line.startswith("SOURCE ")}
    check(seen == modules, "Compiled module inventory mismatch")
    count = 4754 + len(modules)
    summary = [m for line in axioms if (m := re.fullmatch(
        rf"AXIOMS PASS {count} modules, (\d+) declarations including generated names", line))]
    check(len(summary) == 1, "Missing declaration audit")
    print(summary[0][0], flush=True)
    total = int(summary[0][1])
    logged("replay-build.log", *lean, "-R", "lean/checks", "-o", str(CHECKS / "Replay.olean"),
           "lean/checks/Replay.lean")
    kernel = logged("kernel.log", *lean, "checks/CombinedReplay.lean", extra_path=True)
    skipped = [int(m[1]) for line in kernel if (m := re.fullmatch(
        r"Skipped (\d+) compiler declarations", line))]
    check(len(skipped) == 1 and
          f"KERNEL PASS {total - skipped[0]} declarations in {count} modules" in kernel,
          "Replay count does not agree with the declaration audit")
    check((modules, cache, fingerprint) == sources(), "Changed inventory during verification")
    print("PASS. Conditional correctness and the specified counts only.", flush=True)


if __name__ == "__main__":
    main()
