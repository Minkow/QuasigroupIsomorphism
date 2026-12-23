import Quasigroup.CallCostOnce

/-! Use the same localized cocycle and reset target as the affine series. Forgetting the charge preserves the full answer definitionally. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.CallCost
open Gluing Gluing.Calls Short Glue Schreier Tensor
universe u v w
variable {G : Type u} [Group G] [Finite G] {M : Type v} [AddCommGroup M]
    [DistribMulAction G M] {A B : G → Prop} {n b c : ℕ}
set_option maxHeartbeats 1400000

variable {D E : AddSubgroup M} (h : InvariantUnder G D) (k : InvariantUnder G E)
    (P : Patch G M) (w : M)
    (f : letI := Section.layerAct h k; Task G (Section.Layer D E) b)
    (r : Record A n b) (prev : ∀ g, A g → P.error g - w ∈ E)

def localTask : At A (fun g => P.error g - w ∈ D) b := by
  letI := Section.layerAct h k
  intro u S ok
  have a (x : groupOf S) : P.error (u*x.val) - w ∈ E :=
    prev _ ((ok _).mpr (by rw [inv_mul_cancel_left]; exact x.property))
  let o := f S (localized h k P w u S a) (project D E (target k P w u S a))
  exact (⟨o.1.val,fun x => (localized_eq h k P w u S a x).symm.trans
    (o.1.property.1 x),o.1.property.2⟩,o.2)

def digit : Record (fun g => A g ∧ P.error g - w ∈ D) (n+1) b :=
  r.once (localTask h k P w f prev)

theorem digit_result :
    letI := Section.layerAct h k
    (digit h k P w f r prev).result = Calls.next h k P w (erase f) r.result prev := rfl

end QIso.CallCost

