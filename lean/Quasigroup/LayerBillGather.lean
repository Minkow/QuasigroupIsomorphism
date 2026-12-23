import Quasigroup.LayerBillBranch
import Quasigroup.CallCostCut

/-! Concatenate the records for the actual representatives at the geometric restriction. Use the previous sum of charges as the index. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.LayerBill
open CallCost MatrixCost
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
variable {c : ℕ}
    (localCost : ∀ {W : Type v} [AddCommGroup W] [DistribMulAction G W] [Finite W],
      ∀ (q : Section G V W) (irr : Simple G W), Detail (s q irr) c)
set_option maxHeartbeats 1980000


def accumulate (L : List J) :
    Bill (L.flatMap (costs ok C (@s) U P w)).sum c := by
  induction L with
  | nil => exact Bill.empty _ _
  | cons t L ih =>
    rw [List.flatMap_cons,List.sum_append]
    exact (branchFee ok C (@s) U.keys (U.restricted P) (P.reset t w) (@localCost)).add ih

def combine : Bill (allCosts ok C (@s) U P w).sum c :=
  accumulate ok C (@s) U P w (@localCost) U.reps

end QIso.LayerBill

