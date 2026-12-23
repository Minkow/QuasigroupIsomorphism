# The conditional theorem on quasigroup isomorphism

This is the source companion to Theorem A.1. The first 16 hexadecimal characters of the SHA-256 of the sorted input manifest identify the snapshot. That manifest covers 4,754 Lean modules, the import-only root, three checkers, the toolchain and Lake files, the root inventory script and the list of mathlib imports. All 4,763 inputs are byte-for-byte copies from the locked project. This guide and the Python driver are packaging aids.

## Check the snapshot

Extract into an empty directory. Run the commands below from the directory containing this file. With Python 3.9 or later, the following check needs neither Lean nor network access.

~~~sh
python3 verify.py --sources-only
~~~

The SHA-256 of `SOURCE.sha256` must be `ecd901d72fde1fd1d8b4842ebd6d9bfa2c07a369ef0fd882ee2d91fd86e01142`. The driver compares every input with this manifest and checks the root imports.

## Rebuild and replay

Install Git, Python 3 and elan. The initial dependency download requires network access and several gigabytes of space. Use the pinned Lean 4.24.0 release. The dependency revisions, including mathlib commit `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`, are in `lake-manifest.json`. Keep those revisions fixed.

~~~sh
elan toolchain install "$(cat lean-toolchain)"
python3 verify.py --fresh --fetch
~~~

The `--fetch` option asks the mathlib cache tool for the modules in `scripts/modules.txt`. If the pinned external Git checkouts and their build products are already present in `.lake/packages`, omit `--fetch`. The `--fresh` option checks that `.lake/build` starts empty. It never deletes anything. To recheck an existing build, run `python3 verify.py` without either option. `LEAN_NUM_THREADS` defaults to 3 and can be set before starting. The driver keeps the build, dependency, axiom and replay logs in `.lake/reproduction/`.

To inspect the checks separately after setting up the dependencies, use the following commands.

~~~sh
python3 scripts/root.py --check
lake build Quasigroup
lake env lean -DwarningAsError=true --run checks/AxisPath.lean
lake env lean -DwarningAsError=true checks/Axioms.lean
lake env lean -DwarningAsError=true --run checks/Replay.lean
~~~

The dependency checker traces the conclusion and the definitions of the answer, total and aggregate to the source plan and the comparison routines. It checks dependencies in the elaborated terms. It does not time an execution.

The axiom checker visits 59,812 declarations including generated names. Its permitted foundational axioms are `Classical.choice`, `Quot.sound` and `propext`. The replay checker reads the project's compiled modules as data. It initializes a fresh environment from the external imports at trust level zero and resubmits the logical declarations to the Lean kernel. It skips 248 nonlogical compiler declarations and gives fresh names to 122 coincident theorem declarations after comparing their types. The expected final line is `KERNEL PASS 59564 declarations`.

## What is proved

Begin with [RebuiltConclusion.lean](Quasigroup/RebuiltConclusion.lean), especially `QIso.Rebuilt.Specification`, `eventually_checked` and `concrete`. For each fixed set of group hypotheses and all sufficiently large orders the theorem covers all pairs of uncolored tables and the two tagged Latin square queries for a fixed source origin. The specification includes coset correctness, rejection and the stated counts. [RebuiltLimit.lean](Quasigroup/RebuiltLimit.lean) defines the limit. The saving of 10⁻¹² applies to that count.

[KnownBoardWindow.lean](Quasigroup/KnownBoardWindow.lean) retains the group hypotheses. [JointClassification.lean](Quasigroup/JointClassification.lean) packages [PrimitiveLaw](Quasigroup/JointPrimitiveLaw.lean) and [ProjectiveLaw](Quasigroup/JointNaturalActions.lean). The paper supplies the two results in Section 9.1.3 at the constant 40, together with the additional group inputs in Section 8.1. These remain hypotheses of the checked implication.

The bit cost of the fast search, the extra input colors and the fast verification bound for negative transcripts are paper arguments. The choice of the bit-time exponent in Section 14.1 is independent of the concrete example for the count. The replay trusts the Lean implementation and imported external libraries. This snapshot contains no compiled project objects, test enumeration programs or external dependency cache.
