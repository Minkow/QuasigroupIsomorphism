#!/usr/bin/env python3
"""Reproduce the conditional Lean claim. Python standard library only."""
from pathlib import Path
import argparse
import hashlib
import json
import os
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
MANIFEST = "ecd901d72fde1fd1d8b4842ebd6d9bfa2c07a369ef0fd882ee2d91fd86e01142"
REVISION = "797c613eb9b6d4ec95db23e3e00af9ac6657f24b"
ENV = os.environ.copy()
ENV.pop("LEAN_PATH", None)
ENV.setdefault("LEAN_NUM_THREADS", "3")
ENV["PYTHONDONTWRITEBYTECODE"] = "1"
ENV["NO_COLOR"] = "1"
EXPECTED_AXIS = [
    "Axis path QIso.Rebuilt.concrete checked. 38899 declarations in 4249 modules.",
    "Axis path QIso.Rebuilt.answer checked. 12940 declarations in 2010 modules.",
    "Axis path QIso.Rebuilt.total checked. 12985 declarations in 2019 modules.",
    "Axis path QIso.Rebuilt.aggregate checked. 13054 declarations in 2036 modules.",
]
EXPECTED_AXIOMS = [
    "PASS   4754 source modules plus umbrella, 59812 declarations including generated names",
    "Axioms [Classical.choice, Quot.sound, propext]",
]
EXPECTED_KERNEL = [
    "Skipped 248 compiler declarations",
    "Rechecking 122 coincident theorem declarations under fresh names",
    "Replaying 59564 declarations from 4754 modules",
    "KERNEL PASS 59564 declarations",
]


def check(ok, message):
    if not ok:
        sys.exit(message)


def digest(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()


def capture(*args):
    return subprocess.check_output(args, cwd=ROOT, env=ENV, text=True).strip()


def sources():
    manifest = ROOT / "SOURCE.sha256"
    check(digest(manifest) == MANIFEST, "Unexpected proof manifest")
    entries = dict(line.split("  ", 1)[::-1] for line in manifest.read_text().splitlines())
    check(len(entries) == 4763, "Unexpected number of proof inputs")
    for name, expected in entries.items():
        path = ROOT / name
        check(path.is_file() and digest(path) == expected, "Input mismatch in " + name)
    modules = {p.relative_to(ROOT).as_posix() for p in (ROOT / "Quasigroup").rglob("*.lean")}
    check(len(modules) == 4754 and modules == {n for n in entries if n.startswith("Quasigroup/")},
          "Mismatch between the project tree and the frozen source list")
    check(not (ROOT / "lakefile.lean").exists(), "Unexpected alternative Lake configuration")
    print("Proof input manifest SHA-256", MANIFEST, flush=True)
    print(capture(sys.executable, "-B", "scripts/root.py", "--check"), flush=True)


def dependencies():
    packages = json.loads((ROOT / "lake-manifest.json").read_text())["packages"]
    for dep in packages:
        name = dep["name"]
        directory = ROOT / ".lake" / "packages" / name
        args = ["git", "--no-optional-locks", "-C", str(directory)]
        actual = capture(*args, "rev-parse", "HEAD")
        check(actual == dep["rev"], "Wrong dependency revision for " + name)
        check(not capture(*args, "status", "--porcelain", "--untracked-files=no"),
              "Changed tracked files in " + name)
        print(name, actual, flush=True)


def run_log(name, args, expected=None):
    output = ROOT / ".lake" / "reproduction" / name
    output.parent.mkdir(parents=True, exist_ok=True)
    print("Running", " ".join(args), flush=True)
    with output.open("w", encoding="utf-8") as stream:
        proc = subprocess.Popen(args, cwd=ROOT, env=ENV, text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        for line in proc.stdout:
            stream.write(line)
            stream.flush()
            if expected is None:
                print(line, end="", flush=True)
        status = proc.wait()
    text = output.read_text(encoding="utf-8")
    if status or re.search(r"PANIC|uncaught exception|(?:^|\s)(?:warning|error):", text, re.M):
        print(text[-2500:], file=sys.stderr)
        sys.exit("Check diagnostics in " + str(output))
    if expected is not None:
        check(text.splitlines()[-len(expected):] == expected, "Unexpected output in " + str(output))
        print("\n".join(expected), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sources-only", action="store_true", help="Check the frozen inputs without Lean or a network connection.")
    parser.add_argument("--fetch", action="store_true", help="Fetch pinned dependencies and their mathlib cache before building.")
    parser.add_argument("--fresh", action="store_true", help="Require an empty project build directory. Never delete cached files.")
    args = parser.parse_args()
    sources()
    if args.sources_only:
        return
    if args.fresh:
        build = ROOT / ".lake" / "build"
        check(not build.exists() or not any(build.iterdir()), "Extract the snapshot in a fresh directory first.")
    v = capture("lean", "--version")
    print(v, flush=True)
    check("version 4.24.0," in v and REVISION in v, "Use the release specified in lean-toolchain")
    print(capture("lake", "--version"), flush=True)
    if args.fetch:
        names = (ROOT / "scripts" / "modules.txt").read_text().split()
        subprocess.run(["lake", "exe", "cache", "get", *names], cwd=ROOT, env=ENV, check=True)
    if (ROOT / ".lake" / "packages").is_dir():
        dependencies()
    ENV["LAKE_NO_CACHE"] = "1"
    run_log("build.log", ["lake", "build", "Quasigroup"])
    dependencies()
    run_log("axis.log", ["lake", "env", "lean", "-DwarningAsError=true", "--run", "checks/AxisPath.lean"], EXPECTED_AXIS)
    run_log("axioms.log", ["lake", "env", "lean", "-DwarningAsError=true", "checks/Axioms.lean"], EXPECTED_AXIOMS)
    run_log("kernel.log", ["lake", "env", "lean", "-DwarningAsError=true", "--run", "checks/Replay.lean"], EXPECTED_KERNEL)
    sources()
    print("PASS. Conditional theorem and specified charges only. See README.md for the trust boundary.")


if __name__ == "__main__":
    main()
