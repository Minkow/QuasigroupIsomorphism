import Quasigroup.MatrixRounds
import Quasigroup.QuotientMaps

/-! The structure-constant version of the computation. The only
matrices used in the definition are left multiplication and the
successive coefficient matrices. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.DirectRadical
open Module
universe u
variable {R : Type u} [Ring R] {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) R]
    [FiniteDimensional (ZMod p) R]

abbrev rank (p : ℕ) [Fact p.Prime] (R : Type u) [Ring R] [Algebra (ZMod p) R] :=
  finrank (ZMod p) R

abbrev regular (p : ℕ) [Fact p.Prime] (R : Type u) [Ring R] [Algebra (ZMod p) R]
    [FiniteDimensional (ZMod p) R] :=
  (Algebra.leftMulMatrix (finBasis (ZMod p) R)).toRingHom

def result (p : ℕ) [Fact p.Prime] (R : Type u) [Ring R] [Algebra (ZMod p) R]
    [FiniteDimensional (ZMod p) R] :=
  run (regular p R) (Nat.log p (rank p R)+1)

theorem regular_kernel (x : R) :
    x ∈ result p R ↔ x ∈ Ring.jacobson R := by
  letI : Finite R := Finite.of_injective _ (finBasis (ZMod p) R).equivFun.injective
  have h := numerical_radical (regular p R) (Algebra.leftMulMatrix_injective _) x
  rw [Fintype.card_fin] at h
  exact h

theorem certificate (D : Presentation R) (x : R) :
    D.π x = 0 ↔ x ∈ result p R := (D.kernel x).trans (regular_kernel _).symm

theorem calls :
    count (regular p R) (Nat.log p (rank p R)+1) ≤
      (Nat.log p (rank p R)+1) * (rank p R)^2 :=
  pairs (regular p R) _

end QIso.DirectRadical
