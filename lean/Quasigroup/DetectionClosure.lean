import Quasigroup.DetectionOutput

/-! A vanishing double difference propagates from arbitrary generating
sets. The two resulting subgroups need not commute. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Detection
open Tensor
universe u v w t r i j l
variable {G : Type u} [Group G]
    {X : Type v} [AddCommGroup X] [DistribMulAction G X]
    {Y : Type w} [AddCommGroup Y] [DistribMulAction G Y]
    {M : Type t} [AddCommGroup M] [DistribMulAction G M]
    {A : Type r} [AddCommGroup A] {B : Type i} [AddCommGroup B]
local notation "End" => AddMonoid.End

open Gluing Subgroup
variable {D : AddSubgroup M} {S T : Set G} {a b : G}


def Silent (D : AddSubgroup M) (a b : G) := ∀ x ∈ D, a • (b • x-x) = b • x-x

namespace Silent

theorem first (h : ∀ g ∈ S, Silent D g b) (m : a ∈ closure S) : Silent D a b := by
  intro x hx
  have e : closure S ≤ MulAction.stabilizer G (b • x-x) :=
    (closure_le _).mpr (fun g t => h g t x hx)
  exact e m

theorem second (stable : InvariantUnder G D) (h : ∀ g ∈ T, Silent D a g)
    (m : b ∈ closure T) : Silent D a b := by
  induction m using Subgroup.closure_induction with
  | mem g hg => exact h g hg
  | one => intro x _; rw [one_smul,sub_self,smul_zero]
  | mul g f _ _ hg hf =>
    intro x hx
    rw [mul_smul,←sub_add_sub_cancel (g • (f • x)) (f • x) x,smul_add,
      hg _ (stable _ _ hx),hf x hx]
  | inv g _ hg =>
    intro x hx
    have k := hg _ (stable g⁻¹ _ hx)
    rw [smul_inv_smul] at k
    rw [←neg_sub,smul_neg,k]

theorem both_sets (stable : InvariantUnder G D) (h : ∀ g ∈ S, ∀ f ∈ T, Silent D g f)
    (e : a ∈ closure S) (m : b ∈ closure T) : Silent D a b :=
  first (fun g s => second stable (h g s) m) e

end Silent

end QIso.Detection
