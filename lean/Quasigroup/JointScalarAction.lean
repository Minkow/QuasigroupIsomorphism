import Quasigroup.JointFieldAction

/-! Every perfect subgroup in the marginal image acts linearly over the commuting field of the irreducible normal subgroup. -/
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

def automorphism : commuting R ≃ₐ[ZMod p] commuting R where
  toFun := twist n g
  invFun := twist n g⁻¹
  left_inv a := by rw [← twist_comp,inv_mul_cancel,twist_one]
  right_inv a := by rw [← twist_comp,mul_inv_cancel,twist_one]
  map_add' a b := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    change g.val (a.val _ + b.val _) = g.val _ + g.val _
    exact map_add _ _ _
  map_mul' a b := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    change g.val (a.val (b.val ((g⁻¹).val x))) = (twist n g a).val ((twist n g b).val x)
    rw [twist_apply,twist_apply,inv]
  commutes' c := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    rw [twist_apply,Algebra.algebraMap_eq_smul_one]
    change g.val (c • (g⁻¹).val x) = c • x
    rw [additive_scalar,back]

def fieldAction : Q.Marginal →* (commuting R ≃ₐ[ZMod p] commuting R) where
  toFun := automorphism n
  map_one' := AlgEquiv.ext (twist_one n)
  map_mul' a b := AlgEquiv.ext (twist_comp n a b)

theorem kernel_iff : g ∈ (fieldAction n).ker ↔
    ∀ a : commuting R, ∀ x : Q.X, a.val (g.val x) = g.val (a.val x) := by
  rw [MonoidHom.mem_ker]
  constructor
  · intro e a x
    have w : twist n g a = a := DFunLike.congr_fun e a
    have d := DFunLike.congr_fun (congrArg Subtype.val w) (g.val x)
    rw [twist_apply,inv] at d
    exact d.symm
  intro h
  apply AlgEquiv.ext
  intro a
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  change (twist n g a).val x = a.val x
  rw [twist_apply,←h,back]

end commuting

end QIso.Tensor.Problem
