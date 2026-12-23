import Quasigroup.LayerBillDown
import Quasigroup.LayerBillSeries
import Quasigroup.CallCostBranch

/-! Both changes of acting group occur before the same simple section is evaluated. A single branch adds no uniform per-layer reserve. -/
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

variable (C : Chain G (⊤ : AddSubgroup V)) (s : LayerTasks A V b)
    (S : List A) (P : Patch (groupOf S) V) (x : V)


variable {c : ℕ}
    (localCost : ∀ {W : Type v} [AddCommGroup W] [DistribMulAction G W] [Finite W],
      ∀ (q : Section G V W) (irr : Simple G W), Detail (s q irr) c)
set_option maxHeartbeats 1980000


def intervalFee (j : ℕ) (e : j < C.length) :
    let l : InvariantUnder A (C.F (j+1)) := fun a => C.stable _ a.val
    let r : InvariantUnder A (C.F j) := fun a => C.stable _ a.val
    letI := Section.layerAct l r
    Detail (interval C (@s) j e) c := by
  letI := Section.layerAct (C.stable (j+1)) (C.stable j)
  let u : InvariantUnder A (C.F (j+1)) := fun a => C.stable _ a.val
  let v : InvariantUnder A (C.F j) := fun a => C.stable _ a.val
  exact carry _ _ (AxisSteps.natural A (C.stable (j+1)) (C.stable j) u v)
    _ (localCost (Section.layer _ _) (C.simple_at j e))

def lowerFee (j : ℕ) (e : j < C.length) :
    let h : ∀ i, InvariantUnder (groupOf S) (C.F i) := fun i a => C.stable i a.val.val
    letI := Section.layerAct (h (j+1)) (h j)
    Detail (lower C (@s) S j e) c := by
  let l : ∀ i, InvariantUnder A (C.F i) := fun i a => C.stable i a.val
  let h : ∀ i, InvariantUnder (groupOf S) (C.F i) := fun i a => l i a.val
  exact downFee (groupOf S) (l _) (l _) (h _) (h _) (interval C (@s) j e)
    (intervalFee C (@s) (@localCost) j e)

def branchFee : Bill (branch ok C (@s) S P x).charges.sum c := by
  let h : ∀ i, InvariantUnder (groupOf S) (C.F i) := fun i a => C.stable i a.val.val
  let z := Calls.initial (Sims.member_subtype (Sims.member_subtype ok A) (groupOf S))
    (internal S) (internal_all S)
  exact finish C.F h C.down C.top (lower C (@s) S) P x (Record.start z b)
    (Bill.empty _ c) (lowerFee C (@s) S (@localCost)) C.bot

end QIso.LayerBill

