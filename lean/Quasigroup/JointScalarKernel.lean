import Quasigroup.JointScalarAction

/-! A normal irreducible subgroup and the terminal derived subgroup have the same commuting field when the former is perfect. -/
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

namespace commuting
variable (n : R.Normal) (g h : Q.Marginal) (f : commuting R)

variable (pos : 0 < Q.a) (irr : ¬ Reducible (Q.preimage R) p Q.X)
include n pos irr

theorem abelian : fieldAction n g * fieldAction n h = fieldAction n h * fieldAction n g := by
  letI : Field (commuting R) := field pos irr
  letI : CommGroup (commuting R ≃ₐ[ZMod p] commuting R) := IsCyclic.commGroup
  exact mul_comm _ _

theorem derived_le : ⁅(⊤ : Subgroup Q.Marginal),⊤⁆ ≤ (fieldAction n).ker := by
  apply Subgroup.commutator_le.mpr
  intro a _ b _
  rw [MonoidHom.mem_ker,map_commutatorElement]
  exact commutatorElement_eq_one_iff_mul_comm.mpr (abelian n a b pos irr)

theorem linear (perf : Perfect H) (m : g ∈ H) (x : Q.X) :
    f.val (g.val x) = g.val (f.val x) := by
  have e : H ≤ (fieldAction n).ker :=
    perf.symm.le.trans ((commutator_mono le_top le_top).trans (derived_le n pos irr))
  exact (kernel_iff n g).mp (e m) f x

theorem equal (perf : Perfect H) (le : R ≤ H) : commuting H = commuting R := by
  apply le_antisymm
  · intro u hu r
    exact hu ⟨r.val,le r.property⟩
  intro u hu r
  exact linear n r.val ⟨u,hu⟩ pos irr perf r.property

end commuting

namespace Anchor
variable (A : Q.Anchor) (s : Q.Input) (b : Q.Base k) (fits : Q.Fits m) (high : 20*m ≤ k)
include b fits high

theorem same_field : commuting (Q.stableGroup s) = commuting A.R :=
  commuting.equal A.normal b.pos (A.simple_action b fits high)
    (Q.stable_perfect s) (A.contained s)

end Anchor

end QIso.Tensor.Problem
