import Quasigroup.AxisStepsAssemble

/-! Cut the group once, using the original composition series in every branch. The restricted layers are not required to stay simple. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisProduct
open Gluing Tensor AxisSteps Short Schreier Glue
universe u v w
variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V] [DistribMulAction G V]
    [Finite G] [Finite V] {A : Subgroup G}
    {member : G → List G → Bool} (ok : ∀ g S, member g S = true ↔ g ∈ groupOf S)
set_option maxHeartbeats 1310000
set_option synthInstance.maxHeartbeats 185000
set_option synthInstance.maxSize 8200

def Restricted (A : Subgroup G) (V : Type v) [AddCommGroup V] [DistribMulAction G V] :=
  ∀ {W : Type v} [AddCommGroup W] [DistribMulAction G W] [Finite W],
    Section G V W → Simple G W → Calls.Solver A W

variable (C : Chain G (⊤ : AddSubgroup V)) (s : Restricted A V)
    (S : List A) (P : Patch (groupOf S) V) (x : V)

def interval (j : ℕ) (e : j < C.length) :
    let l : InvariantUnder A (C.F (j+1)) := fun a => C.stable _ a.val
    let r : InvariantUnder A (C.F j) := fun a => C.stable _ a.val
    letI := Section.layerAct l r
    Calls.Solver A (Section.Layer (C.F (j+1)) (C.F j)) := by
  letI := Section.layerAct (C.stable (j+1)) (C.stable j)
  dsimp only
  rw [AxisSteps.natural A (C.stable (j+1)) (C.stable j)]
  exact s (Section.layer _ _) (C.simple_at j e)

def walk : Calls.Result (fun g => P.error g = x) C.length := by
  let l : ∀ j, InvariantUnder A (C.F j) := fun j a => C.stable j a.val
  let h : ∀ j, InvariantUnder (groupOf S) (C.F j) := fun j a => l j a.val
  let lower (j : ℕ) (hj : j < C.length) :
      letI := Section.layerAct (h (j+1)) (h j)
      Calls.Solver (groupOf S) (Section.Layer (C.F (j+1)) (C.F j)) :=
    AxisSteps.down (groupOf S) (l _) (l _) (h _) (h _) (interval C (@s) j hj)
  let zero := Calls.initial (Sims.member_subtype (Sims.member_subtype ok A) (groupOf S))
    (internal S) (internal_all S)
  let y := Calls.series C.F h C.down C.top lower P x zero C.bot
  exact (y.change (B := fun g => P.error g = x) (fun _ => ⟨fun a => ⟨trivial,a⟩,And.right⟩)).recount
    (Nat.zero_add _)

def localSolver : Calls.Solver A V := by
  intro L Q y
  let z := walk ok C (@s) L Q y
  exact ⟨z.state,z.correct,z.small⟩

end QIso.AxisProduct

