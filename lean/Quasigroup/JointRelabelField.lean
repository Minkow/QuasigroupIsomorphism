import Quasigroup.JointIntrinsicScalars

/-! Transport a basis and all elementary matrices across an identification of scalar fields. The identification need only occur in the proof of fullness. -/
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

namespace Invariants
variable {K : Type v} [Field K] [Module K Q.X] (e : Over K R)

open Matrix
open scoped Matrix
variable {I : Type v} [Fintype I] [DecidableEq I] (b : Q.X ≃ₗ[K] (I → K))

variable {F : Type v} [Field F] [Module F Q.X] (u : K ≃+* F)
  (same : ∀ (a : K) (x : Q.X), u a • x = a • x) (d : Q.X ≃ₗ[F] (I → F))

omit [Fintype I] [DecidableEq I] in
def descend : Q.X ≃ₗ[K] (I → K) where
  toFun x i := u.symm (d x i)
  invFun y := d.symm (fun i => u (y i))
  left_inv x := by simp
  right_inv y := by simp
  map_add' x y := by ext i; simp
  map_smul' a x := by
    ext i
    change u.symm (d (a • x) i) = a * u.symm (d x i)
    rw [←same,map_smul,Pi.smul_apply,smul_eq_mul,map_mul,u.symm_apply_apply]

theorem move_value (i j l : I) (a : K) (x : I → K) :
    (transvection i j a *ᵥ x) l = x l + if l = i then a*x j else 0 := by
  rw [transvection,add_mulVec,one_mulVec,single_mulVec,Pi.add_apply]
  by_cases h : l = i
  · subst l; simp only [Function.update_self,if_pos]
  simp [h]

include same d e in
theorem change_full (a : ContainsSL K R) (r : Over F R) :
    Twins.Natural.Full (r.matrices d) := by
  intro i j n t
  let b := descend u same d
  obtain ⟨g,h⟩ := a.full e b i j n (u.symm t)
  refine ⟨g,ext_of_mulVec_single (fun z => ?_)⟩
  suffices ∀ v, r.matrices d g *ᵥ v = transvection i j t *ᵥ v from this _
  intro v
  rw [r.law]
  have m := e.law b g (b (d.symm v))
  rw [h,b.symm_apply_apply] at m
  ext l
  apply u.symm.injective
  have k := congrFun m.symm l
  rw [move_value] at k
  change u.symm (d (g.val.val (d.symm v)) l) = u.symm (d (d.symm v) l) +
    (if l = i then u.symm t * u.symm (d (d.symm v) j) else 0) at k
  rw [d.apply_symm_apply] at k
  rw [move_value,k,map_add]
  split <;> simp

end Invariants

end QIso.Tensor.Problem
