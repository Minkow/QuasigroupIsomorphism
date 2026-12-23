import Quasigroup.CallCostLayer

/-! Compare the charged run with the old walk on the generators that survive the cut. No assumption on irreducibility after restriction enters this comparison. -/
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


def lower (j : ℕ) (hj : j < C.length) :
    let h : ∀ i, InvariantUnder (groupOf S) (C.F i) := fun i a => C.stable i a.val.val
    letI := Section.layerAct (h (j+1)) (h j)
    Task (groupOf S) (Section.Layer (C.F (j+1)) (C.F j)) b := by
  let l : ∀ i, InvariantUnder A (C.F i) := fun i a => C.stable i a.val
  let h : ∀ i, InvariantUnder (groupOf S) (C.F i) := fun i a => l i a.val
  exact down (groupOf S) (l _) (l _) (h _) (h _) (interval C (@s) j hj)

theorem lower_eq :
    let l : ∀ i, InvariantUnder A (C.F i) := fun i a => C.stable i a.val
    let h : ∀ i, InvariantUnder (groupOf S) (C.F i) := fun i a => l i a.val
    plain C.F h (lower C (@s) S) =
      fun j hj => AxisSteps.down (groupOf S) (l _) (l _) (h _) (h _)
        (AxisProduct.interval C (layers (@s)) j hj) := by
  intro l h
  funext j hj
  letI := Section.layerAct (l (j+1)) (l j)
  exact (down_eq (groupOf S) (l _) (l _) (h _) (h _) (interval C (@s) j hj)).trans
    (congrArg (AxisSteps.down (groupOf S) (l _) (l _) (h _) (h _)) (interval_eq C (@s) j hj))

def branch : Record (fun g => P.error g = x) C.length b := by
  let h : ∀ i, InvariantUnder (groupOf S) (C.F i) := fun i a => C.stable i a.val.val
  let z := Calls.initial (Sims.member_subtype (Sims.member_subtype ok A) (groupOf S))
    (internal S) (internal_all S)
  let y := run C.F h C.down C.top (lower C (@s) S) P x (Record.start z b) C.bot
  let q := y.change (B := fun g => P.error g = x) (fun _ => ⟨fun a => ⟨trivial,a⟩,And.right⟩)
  exact ⟨q.result.recount (Nat.zero_add _),q.charges,q.length,q.each⟩

theorem branch_result :
    (branch ok C (@s) S P x).result = AxisProduct.walk ok C (layers (@s)) S P x := by
  simp only [branch,Record.change,run_result,lower_eq]
  rfl

end QIso.CallCost

