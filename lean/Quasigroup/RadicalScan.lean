import Quasigroup.GreatestNil

/-! Correctness of the scan in the original input basis. The
matrices used for numerical determinant computations may be given
before the flag or the components are known. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Multiplicity
open Polynomial Finset
universe u v w t
variable {p : ℕ} [Fact p.Prime]
    {R : Type u} [Ring R] {ν : Type v} [Fintype ν] [DecidableEq ν]
    {ι : Type w} [Fintype ι] [DecidableEq ι]
    {K : ι → Type t} [∀ j, Field (K j)] [∀ j, Algebra (ZMod p) (K j)]
    {m : ι → ℕ} {n : ℕ}

variable (A B : R →+* Matrix ν ν (ZMod p)) (e : (Matrix ν ν (ZMod p))ˣ)

theorem unchanged (h : ∀ x, B x = e.val * A x * (e⁻¹).val) (Y : Set R) (k : ℕ) :
    scan p A Y k = scan p B Y k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [scan,scan,ih]
    ext x
    simp only [Set.mem_setOf_eq,h,← Matrix.reverse_charpoly,Matrix.charpoly_units_conj]

namespace Diagram
variable (D : Diagram p R ν K m n)
    (basis : ∀ x, D.act x = e.val * A x * (e⁻¹).val) (faithful : Function.Injective A)

include basis faithful in
theorem true_action : Function.Injective D.act := by
  intro x y he
  apply faithful
  rw [basis,basis] at he
  exact e.isUnit.mul_right_inj.mp ((e⁻¹).isUnit.mul_left_inj.mp he)

variable [Module (ZMod p) R] (Y : Set R) (spans : Submodule.span (ZMod p) Y = ⊤)

include basis faithful spans in
theorem calculation {d : ℕ} (bound : n ≤ d) (x : R) :
    x ∈ scan p A Y (Nat.log p d + 1) ↔ ∀ a b, IsNilpotent (a*x*b) := by
  rw [unchanged A D.act e basis,D.computes Y spans bound,
    ← D.intrinsic (D.true_action A e basis faithful),D.mem]
  rfl

end Diagram
end QIso.Multiplicity
