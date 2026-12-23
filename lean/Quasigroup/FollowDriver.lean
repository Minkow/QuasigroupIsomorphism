import Quasigroup.FollowNode

/-! The compiled script meets the local price and coverage tests for every vertex, with no externally supplied tree or path witness. -/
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

theorem branch_ok (ok : D.Proper s) (r : Route n z D) (l : List (View D Q)) (g : Perm α) :
    (branch ok r l).means represents accepts g ↔ ∃ W ∈ l, g ∈ W.live := by
  unfold branch
  split
  next yes =>
    change (∃ i : Fin l.length, g ∈ (l.get i).live) ↔ _
    constructor
    · rintro ⟨i,h⟩
      exact ⟨l.get i,l.get_mem i,h⟩
    rintro ⟨W,e,h⟩
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp e
    exact ⟨i,h⟩
  next no =>
    have u : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [Instruction.means,u]

theorem legal : Legal (program b t x schedule) measure := by
  intro X
  cases X with
  | root =>
    exact fun _ => Local.beginHere _ rfl b.upper
  | @active C h r v =>
    cases r with
    | done => exact True.intro
    | @more C D k e q =>
      rw [program,proceed,after,branch]
      split
      · exact fun _ => local_legal b h e v
      exact True.intro

theorem operates : Exact (program b t x schedule) represents accepts := by
  intro X g
  cases X with
  | root =>
    rw [program,Instruction.means]
    change P.Iso Q g ↔ ∃ i, g ∈ (View.seed P Q x ((Fintype.equivFin α).symm i)).live
    rw [View.seed_union P Q x]
    exact Equiv.exists_congr (Fintype.equivFin α) (fun y => by rw [Equiv.symm_apply_apply])
  | @active C h r v =>
    cases r with
    | done a => exact t.exact a v g
    | @more C D k e q =>
      rw [program,proceed,after,branch_ok]
      exact (respond b.ambient e v).union_iff g

theorem correct :
    Correct (program b t x schedule) measure accepts .root (target P Q) :=
  ⟨legal b t x schedule,rfl,operates b t x schedule,fun _ => Iff.rfl⟩

end Node

end QIso.Follow

