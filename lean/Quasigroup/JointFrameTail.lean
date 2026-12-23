import Quasigroup.JointIntrinsicField
import Quasigroup.SignedIndexKey

/-! Fixing a small complement costs one vector image per extension-field basis vector. The membership test reads just those same vectors. -/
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

namespace Frames
open Invariants Parabolic Parabolic.Side Signed
variable {K : Type v} [Field K] [Module K Q.X]
  {I : Type v} {W : Type v} [AddCommGroup W] [Module K W]
  (R : Subgroup Q.Marginal) (b : Q.X ≃ₗ[K] V I K × W)
set_option maxHeartbeats 620000
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 125000

def tail : W →ₗ[K] Q.X := b.symm.toLinearMap.comp (LinearMap.inr K _ _)
def front : V I K →ₗ[K] Q.X := b.symm.toLinearMap.comp (LinearMap.inl K _ _)

theorem sum (x : Q.X) : front b (b x).1 + tail b (b x).2 = x := by
  change b.symm ((b x).1,0) + b.symm (0,(b x).2) = x
  rw [←map_add,Prod.mk_add_mk,add_zero,zero_add,b.symm_apply_apply]

theorem back (z : V I K) : b (front b z) = (z,0) := b.apply_symm_apply _
theorem endback (z : W) : b (tail b z) = (0,z) := b.apply_symm_apply _

def keep : Subgroup R where
  carrier := {g | ∀ w, g.val.val (tail b w) = tail b w}
  one_mem' _ := rfl
  mul_mem' {g h} a d w := by
    change g.val.val (h.val.val _) = _
    rw [d w,a w]
  inv_mem' {g} a w := by
    change g.val.val.symm (tail b w) = tail b w
    exact g.val.val.symm_apply_eq.mpr (a w).symm

variable {R} (e : Over K R) [FiniteDimensional K W]

def images (g : R) := fun i => g.val.val (tail b (finBasis K W i))

include e in
theorem same (g h : R) (d : images b g = images b h) (w : W) :
    g.val.val (tail b w) = h.val.val (tail b w) :=
  LinearMap.congr_fun ((finBasis K W).ext
    (f₁ := (e.representation g).comp (tail b))
    (f₂ := (e.representation h).comp (tail b)) (congrFun d)) w

def test (g : R) := decide (images b g = images b (1:R))

include e in
theorem correct (g : R) : test b g = true ↔ g ∈ keep R b := by
  rw [test,decide_eq_true_eq]
  exact ⟨same b e g 1,fun h => funext fun i => h (finBasis K W i)⟩

include e in
theorem price : (keep R b).index ≤ Nat.card Q.X ^ finrank K W := by
  rw [←relIndex_top_right]
  let code := fun a : (⊤ : Subgroup R) => images b a.val
  have u := left_index (keep R b) ⊤ code (by
    intro a d q w
    change a.val.val.val.symm (d.val.val.val (tail b w)) = tail b w
    rw [← same b e a.val d.val q,a.val.val.val.symm_apply_apply])
  rwa [Nat.card_fun,Nat.card_fin] at u

end Frames

end QIso.Tensor.Problem
