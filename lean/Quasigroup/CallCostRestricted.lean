import Quasigroup.CallCostBranch
import Quasigroup.CallCostPotential

/-! Move the layer-wise bounds to the restricted action and sum them on one live branch. -/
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

variable (C : Chain G (⊤ : AddSubgroup V)) (s : LayerTasks A V b)
    (S : List A) (P : Patch (groupOf S) V) (x : V)


open Mixed
variable {N : ℕ}
    (localCost : ∀ {W : Type v} [AddCommGroup W] [DistribMulAction G W] [Finite W],
      ∀ (q : Section G V W) (irr : Simple G W), Fits (s q irr) (budget N (width W)))
set_option maxHeartbeats 1980000

include localCost

theorem interval_cost (j : ℕ) (e : j < C.length) :
    let l : InvariantUnder A (C.F (j+1)) := fun a => C.stable _ a.val
    let r : InvariantUnder A (C.F j) := fun a => C.stable _ a.val
    letI := Section.layerAct l r
    Fits (interval C (@s) j e) (budget N (width (Section.Layer (C.F (j+1)) (C.F j)))) := by
  letI := Section.layerAct (C.stable (j+1)) (C.stable j)
  let u : InvariantUnder A (C.F (j+1)) := fun a => C.stable _ a.val
  let v : InvariantUnder A (C.F j) := fun a => C.stable _ a.val
  exact transport _ _ (AxisSteps.natural A (C.stable (j+1)) (C.stable j) u v)
    _ (localCost (Section.layer _ _) (C.simple_at j e))

theorem lower_cost (j : ℕ) (e : j < C.length) :
    let h : ∀ i, InvariantUnder (groupOf S) (C.F i) := fun i a => C.stable i a.val.val
    letI := Section.layerAct (h (j+1)) (h j)
    Fits (lower C (@s) S j e) (budget N (width (Section.Layer (C.F (j+1)) (C.F j)))) := by
  let l : ∀ i, InvariantUnder A (C.F i) := fun i a => C.stable i a.val
  let h : ∀ i, InvariantUnder (groupOf S) (C.F i) := fun i a => l i a.val
  exact down_bound (groupOf S) (l _) (l _) (h _) (h _) (interval C (@s) j e)
    (interval_cost C (@s) (@localCost) j e)

theorem branch_cost :
    (branch ok C (@s) S P x).charges.sum ≤ budget N (width V) := by
  let h : ∀ i, InvariantUnder (groupOf S) (C.F i) := fun i a => C.stable i a.val.val
  let z := Calls.initial (Sims.member_subtype (Sims.member_subtype ok A) (groupOf S))
    (internal S) (internal_all S)
  have a := spent C.F h C.down C.top (lower C (@s) S) P x (Record.start z b)
    (lower_cost C (@s) S (@localCost)) C.bot
  exact a.trans (Nat.zero_add _).le

end QIso.CallCost

