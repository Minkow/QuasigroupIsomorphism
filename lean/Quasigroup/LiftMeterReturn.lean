import Quasigroup.LiftMeterSolver
import Quasigroup.ReturnCapRecover

/-! A successful coarse coset triggers one invocation on its own stabilizer. Use the same result for the corrections and the counter. An empty coarse answer makes zero calls. -/
set_option autoImplicit false
namespace QIso.LiftMeter
open Short Shifts Schreier VectorModel
universe u v w r t l
variable {G : Type u} [Group G] {n b a m : ℕ}
set_option maxHeartbeats 880000
set_option synthInstance.maxHeartbeats 170000
open Glue
variable [Finite G] {I : Type u} {D : Type u} [AddCommGroup D] {R : Type} [AddCommGroup R]
    {Z : Type} {K : Type} {B : K → Type} [∀ k, AddCommGroup (B k)]
    {P : Action G I D R} {φ : ∀ k, R →+ B k} {f h : Pattern I R Z}
variable [DecidableEq R] [Fintype K] {N : Subgroup G} [N.Normal] (d : P.Layer N)
    {X : Type r} [Finite X] (seen : ReturnCap.Reads X (fun g : N => P.offset g.val))
    (bound : Nat.card X ≤ b)
    {L : List f.Open} (all : ∀ i, i ∈ L) {T : List N} (gen : groupOf T = ⊤)
    {member : G → List G → Bool} (ok : ∀ g S, member g S = true ↔ g ∈ groupOf S)
    (split : Nonempty (Split φ)) (M : Meter P φ f h n)
    (A : Board G) (read : ∀ g, P.Exact f h g ↔ A.Match g)
    (s : State G) (hs : (reply s).Correct (P.Coarse φ f h))

def back : Trace A n :=
  match s with
  | none => ⟨⟨none,fun g => (read g).symm.trans (Action.rejected hs g)⟩,0,Nat.zero_le _,
      fun e => (e rfl).elim⟩
  | some (g,U) =>
    let q : P.CoarseAnswer φ f h g U := ⟨hs⟩
    let z := M.solve q
    ⟨⟨q.back d L b T member z.state,fun x => (read x).symm.trans
      (ReturnCap.back d seen q bound all gen ok split.some z.state z.correct x)⟩,
      z.calls,z.upper,fun nz => z.full (fun e => nz (by
        change q.back d L b T member z.state = none
        rw [e]
        rfl))⟩

theorem erased :
    (back d seen bound all gen ok split M A read s hs).answer.val =
    (ReturnCap.recover d seen bound all gen ok split M.erase s hs).val := by
  rcases s with _ | ⟨g,U⟩ <;> rfl

theorem counted :
    (back d seen bound all gen ok split M A read s hs).calls = M.steps s hs := by
  rcases s with _ | ⟨g,U⟩ <;> rfl

end QIso.LiftMeter

