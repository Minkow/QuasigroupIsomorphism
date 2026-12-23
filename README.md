# Finite quasigroup isomorphism

Lean 4 proofs accompanying *Finite quasigroup isomorphism in $n^{O((\log n)^{1-\varepsilon})}$ time*, by Minyu Chen and Guoqiang Li.

**Theorem A.1.** Given the five group-theoretic hypotheses below, the search computes the full isomorphism coset of two uncolored quasigroup tables of the same sufficiently large order. It rejects exactly when no isomorphism exists. The proof also bounds the specified calls, scans and sifts and covers the two tagged Latin square problems.

## Reading the proof

Start with [RebuiltConclusion.lean](lean/Quasigroup/RebuiltConclusion.lean). The definition `Specification` states what is returned and what is counted. The theorem `eventually_checked` chooses a threshold independent of the input tables. Its specialization `concrete` uses $\varepsilon=10^{-12}$ for the [operation count](lean/Quasigroup/RebuiltPrice.lean).

The argument takes [KnownBoard.Laws](lean/Quasigroup/KnownBoardWindow.lean) as an explicit parameter. Section 8 of the paper uses a [primitive permutation bound](lean/Quasigroup/SimpleSize.lean), [two-generation](lean/Quasigroup/SocleAut.lean) and [solvability of outer automorphism groups](lean/Quasigroup/OuterAction.lean). Section 9 proves the [primitive linear](lean/Quasigroup/JointPrimitiveLaw.lean) and [projective](lean/Quasigroup/JointNaturalActions.lean) statements. All five remain hypotheses of the Lean theorem in this snapshot.

The deterministic bit-time bound in Theorem 1.1 uses a separately chosen exponent. The paper gives the bit analysis, the treatment of additional colors, and the length and verification bounds for rejection transcripts. These conclusions lie outside the formal statement.

## Reproducing the checks

For an offline check of the proof inputs and imports, run the following from the repository root with Python 3.9 or later.

```sh
python3 lean/verify.py --sources-only
```

For a fresh build and kernel replay, use Git and elan in a clean checkout.

```sh
cd lean
elan toolchain install "$(cat lean-toolchain)"
python3 verify.py --fresh --fetch
```

The [reproduction guide](lean/README.md) explains the pinned dependencies, the separate checks and the trust boundary. Lean 4.24.0 replays 59,564 logical declarations from 4,754 modules over the imported libraries. The expected final kernel line is `KERNEL PASS 59564 declarations`.

The [proof input manifest](lean/SOURCE.sha256) has SHA-256 digest `ecd901d72fde1fd1d8b4842ebd6d9bfa2c07a369ef0fd882ee2d91fd86e01142`. The files under `lean/` match the separately distributed archive `qiso-lean-ecd901d72fde1fd1.zip`.
