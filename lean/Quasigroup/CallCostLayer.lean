import Quasigroup.CallCostDown
import Quasigroup.CallCostSeries
import Quasigroup.AxisProductOnce

/-! Tag each restricted layer with a task. The layer is simple for the original group, which suffices for the construction. -/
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


def LayerTasks (A : Subgroup G) (V : Type v) [AddCommGroup V] [DistribMulAction G V] (b : ℕ) :=
  ∀ {W : Type v} [AddCommGroup W] [DistribMulAction G W] [Finite W],
    Section G V W → Simple G W → Task A W b

variable (C : Chain G (⊤ : AddSubgroup V)) (s : LayerTasks A V b)

def layers : Restricted A V := by
  intro W _ _ _ e k
  exact erase (s e k)

def interval (j : ℕ) (e : j < C.length) :
    let l : InvariantUnder A (C.F (j+1)) := fun a => C.stable _ a.val
    let r : InvariantUnder A (C.F j) := fun a => C.stable _ a.val
    letI := Section.layerAct l r
    Task A (Section.Layer (C.F (j+1)) (C.F j)) b := by
  letI := Section.layerAct (C.stable (j+1)) (C.stable j)
  dsimp only
  rw [AxisSteps.natural A (C.stable (j+1)) (C.stable j)]
  exact s (Section.layer _ _) (C.simple_at j e)


theorem interval_eq (j : ℕ) (e : j < C.length) :
    let l : InvariantUnder A (C.F (j+1)) := fun a => C.stable _ a.val
    let r : InvariantUnder A (C.F j) := fun a => C.stable _ a.val
    letI := Section.layerAct l r
    erase (interval C (@s) j e) = AxisProduct.interval C (layers (@s)) j e := by
  letI := Section.layerAct (C.stable (j+1)) (C.stable j)
  let u : InvariantUnder A (C.F (j+1)) := fun a => C.stable _ a.val
  let v : InvariantUnder A (C.F j) := fun a => C.stable _ a.val
  exact move _ _ (AxisSteps.natural A (C.stable (j+1)) (C.stable j) u v)
    (s (Section.layer _ _) (C.simple_at j e))

end QIso.CallCost

