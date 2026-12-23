import Quasigroup.AxisStepsLayer

/-! An exact oracle reduction to irreducible subquotients. Every equation is posed on the subgroup left by the previous layers, with the target translated by the actual representative. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisSteps
open Gluing Tensor Short Schreier Glue Subgroup
universe u v w
variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V] [DistribMulAction G V]
    {X : Type w} [AddCommGroup X] [DistribMulAction G X]
    {D E : AddSubgroup V} {p n e b : ℕ}
set_option maxHeartbeats 775000

variable [Finite G] [Finite V] {member : G → List G → Bool}
    (ok : ∀ g S, member g S = true ↔ g ∈ groupOf S)
def Pieces (G V : Type*) [Group G] [Finite G] [AddCommGroup V] [DistribMulAction G V] :=
  ∀ {W : Type v} [AddCommGroup W] [DistribMulAction G W] [Finite W],
    Section G V W → Simple G W → Calls.Solver G W

variable (C : Chain G (⊤ : AddSubgroup V)) (solve : Pieces.{v} G V)
    (S : List G) (P : Patch (groupOf S) V) (w : V)

def run : Calls.Result (fun g => P.error g = w) C.length := by
  have h : ∀ j, InvariantUnder (groupOf S) (C.F j) := fun j g => C.stable j g.val
  let lower (j : ℕ) (hj : j < C.length) :
      letI := Section.layerAct (h (j+1)) (h j)
      Calls.Solver (groupOf S) (Section.Layer (C.F (j+1)) (C.F j)) := by
    letI := Section.layerAct (C.stable (j+1)) (C.stable j)
    exact down (groupOf S) (C.stable (j+1)) (C.stable j) (h (j+1)) (h j)
      (solve (Section.layer _ _) (C.simple_at j hj))
  let zero := Calls.initial (Sims.member_subtype ok (groupOf S)) (internal S) (internal_all S)
  let y := Calls.series C.F h C.down C.top lower P w zero C.bot
  exact (y.change (B := fun g => P.error g = w) (fun _ => ⟨fun a => ⟨trivial,a⟩,And.right⟩)).recount
    (Nat.zero_add _)

def assemble : Calls.Solver G V := by
  intro T Q y
  let d := run ok (chain G V) (@solve) T Q y
  exact ⟨d.state,d.correct,d.small⟩

theorem calls :
    let y := run ok C (@solve) S P w
    2^y.calls ≤ Nat.card V ∧ (y.state ≠ none → y.calls = C.length) := by
  refine ⟨(Nat.pow_le_pow_right (by decide : 0 < 2) (run ok C (@solve) S P w).upper).trans ?_,
    (run ok C (@solve) S P w).full⟩
  simpa only [AddSubgroup.card_top] using C.height

end QIso.AxisSteps

