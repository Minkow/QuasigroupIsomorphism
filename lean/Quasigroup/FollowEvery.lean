import Quasigroup.FollowFits
import Quasigroup.StackSeen
import Quasigroup.FollowDriver

/-! The persistent group representation now follows for every reachable vertex of the actual program. Rejected subtrees satisfy the same invariant. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Follow
open Finset Geometry Agenda Equiv
universe u v w t
variable {α : Type u}
variable [Fintype α] {P Q : Table α} {H : Stage P} {K : Stage Q}
  {C D : Config P} {s : Stack.Scale} {n z k : ℕ} {p : Page H} {L : List (Page H)}
open Stack
variable (b : Setup α n z s) (t : Terminal P Q)
namespace Node
variable (x : α) (schedule : Route n z (initial P x))
open Carry

def HasCover : Node P Q n z s → Prop
  | .root => True
  | .active (C := C) _ _ V =>
      ∃ l, Fits s C.stage.level l ∧ Certified V.sheet l (price n z)

theorem maintains (X : Node P Q n z s) (m : HasCover X) :
    (program b t x schedule X).next HasCover := by
  cases X with
  | root =>
    rw [program,Instruction.next]
    intro i
    exact ⟨[],Fits.empty _ (logCount_nonneg _),
      Carry.initial P Q x ((Fintype.equivFin α).symm i) (price n z)⟩
  | @active C h r v =>
    obtain ⟨l,w,u⟩ := m
    cases r with
    | done => exact True.intro
    | @more C D k e q =>
      rw [program,proceed,after,branch]
      split
      · intro i
        exact ⟨nextAxes e l,w.step b h e,
          Follow.update b.ambient b.ready.largeZ.pos e u
            ((respond b.ambient e v).branches.get_mem i)⟩
      exact True.intro

theorem has_cover {X : Node P Q n z s} (r : Seen (program b t x schedule) .root X) :
    HasCover X := r.invariant HasCover trivial (maintains b t x schedule)

theorem persistent {h : C.Proper s} {r : Route n z C} {V : View C Q}
    (seen : Seen (program b t x schedule) .root (.active h r V)) :
    ∃ l, Fits s C.stage.level l ∧ Certified V.sheet l (price n z) :=
  has_cover b t x schedule seen

end Node

end QIso.Follow

