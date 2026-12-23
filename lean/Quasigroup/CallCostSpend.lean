import Quasigroup.CallCostWidth

/-! The localized solver is evaluated on the live subgroup only. A missing prefix spends zero without requiring any bound on later subgroups. -/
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

theorem spend (hc : letI := Section.layerAct h k; Fits f c) :
    (digit h k P w f r prev).charges.sum ≤ r.charges.sum + c := by
  letI := Section.layerAct h k
  change (r.charges ++ bill r.result (localTask h k P w f prev)).sum ≤ _
  rw [List.sum_append]
  refine Nat.add_le_add_left (bill_le _ _ ?_) _
  intro u S e
  have a (x : groupOf S) : P.error (u*x.val) - w ∈ E :=
    prev _ ((e _).mpr (by rw [inv_mul_cancel_left]; exact x.property))
  exact hc S (localized h k P w u S a) (project D E (target k P w u S a))

end QIso.CallCost

