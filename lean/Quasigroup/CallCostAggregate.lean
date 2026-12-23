import Quasigroup.CallCostRestricted
import Quasigroup.CallCostCut

/-! The projected index occurs once. Summing the mixed solver charges over representatives incurs no further factor for the length of the chain. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.CallCost
open AxisProduct
open Gluing Tensor AxisSteps Short Schreier Glue
universe u v w
variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V] [DistribMulAction G V]
    [Finite G] [Finite V] {A : Subgroup G} {b : ℕ}
    {member : G → List G → Bool} (ok : ∀ g S, member g S = true ↔ g ∈ groupOf S)
set_option maxHeartbeats 1310000
set_option synthInstance.maxHeartbeats 185000
set_option synthInstance.maxSize 8200


open Calls
variable (C : Chain G (⊤ : AddSubgroup V)) (s : LayerTasks A V b)
    {q : ℕ} {J : Subgroup G} (U : Split A J q) (P : Patch J V) (w : V)
open Mixed
variable {N : ℕ}
    (localCost : ∀ {W : Type v} [AddCommGroup W] [DistribMulAction G W] [Finite W],
      ∀ (q : Section G V W) (irr : Simple G W), Fits (s q irr) (budget N (width W)))
set_option maxHeartbeats 1980000

include localCost in
theorem aggregate :
    (allCosts ok C (@s) U P w).sum ≤ U.reps.length * budget N (width V) := by
  have aux (L : List J) :
      (L.flatMap (costs ok C (@s) U P w)).sum ≤ L.length * budget N (width V) := by
    induction L with
    | nil => simp
    | cons t L ih =>
      rw [List.flatMap_cons,List.sum_append,List.length_cons,Nat.succ_mul,
        Nat.add_comm (L.length*_)]
      exact Nat.add_le_add
        (branch_cost ok C (@s) U.keys (U.restricted P) (P.reset t w) (@localCost)) ih
  exact aux _

end QIso.CallCost

