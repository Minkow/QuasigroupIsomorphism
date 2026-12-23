import Quasigroup.JointAbelianFactor
import Quasigroup.JointFormRatio

/-! The terminal perfect group preserves every prime-field bilinear form invariant under the normal irreducible group, including in characteristic two. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Tensor.Problem
open Gluing Gluing.Patch Short Module
attribute [local instance] diagonal
universe u v w t i
variable {p : ℕ} [Fact p.Prime] {m L : ℕ} (Q : Problem.{u,v,w} p)

open Subgroup CyclicScan Moving
variable {k c : ℕ}

open Separation

variable {Q} {R : Subgroup Q.Marginal} {H : Subgroup Q.Marginal}
local notation "Lin" => Module.End

namespace PrimeForm
open commuting
variable {B : LinearMap.BilinForm (ZMod p) Q.X}

variable (n : R.Normal) (irr : ¬ Reducible (Q.preimage R) p Q.X)
  (fix : Fixed R B) (nz : B ≠ 0)

variable (pos : 0 < Q.a) (perf : Perfect H)

include n irr fix pos

theorem derived_fixed (lin : H ≤ (fieldAction n).ker) : Fixed ⁅H,H⁆ B := by
  by_cases z : B = 0
  · subst B
    exact fun _ _ _ _ => rfl
  letI : Field (commuting R) := commuting.field pos irr
  let a := weight n irr fix z
  have m : ∀ g ∈ H, ∀ h ∈ H, a (g*h) = a g * a h := by
    intro g _ h hh
    exact (product n irr fix z lin g h hh).trans (mul_comm _ _)
  intro g hg x y
  have e : weight n irr fix z g = 1 :=
    derived_factor a (one n irr fix z) m g hg
  rw [← read n irr fix z,e]
  rfl

include perf in
theorem preserves : Fixed H B := by
  have e : H ≤ (fieldAction n).ker :=
    perf.symm.le.trans ((commutator_mono le_top le_top).trans (derived_le n pos irr))
  intro g h
  exact derived_fixed n irr fix pos e _ (perf.symm.le h)

end PrimeForm

namespace Anchor
variable (A : Q.Anchor) (s : Q.Input) (b : Q.Base k) (fits : Q.Fits m) (high : 20*m ≤ k)
include b fits high

theorem same_forms (B : LinearMap.BilinForm (ZMod p) Q.X) :
    PrimeForm.Fixed (Q.stableGroup s) B ↔ PrimeForm.Fixed A.R B :=
  ⟨fun w g h => w g (A.contained s h),fun w =>
    PrimeForm.preserves A.normal (A.simple_action b fits high) w b.pos (Q.stable_perfect s)⟩

end Anchor

end QIso.Tensor.Problem
