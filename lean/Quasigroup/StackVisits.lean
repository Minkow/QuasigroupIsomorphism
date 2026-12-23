import Quasigroup.StackSeen
import Quasigroup.StackCorrect

/-! A preorder list with multiplicity. It contains exactly the expanded vertices. In particular no dummy terminal at depth zero is reported. -/
set_option autoImplicit false
namespace QIso.Stack
open Finset
universe u v w
variable {X : Type u} {Y : Type v} {Z : Type w}
  {D : Script X Y} {w : X → ℝ} {x y : X} {n : ℕ}

def visits (D : Script X Y) : ℕ → X → List X
  | 0,_ => []
  | n+1,x => x :: match D x with
    | .stop _ => []
    | .fork k _ c => (List.finRange k).flatMap fun i => visits D n (c i)

theorem visited (h : y ∈ visits D n x) : Seen D x y := by
  induction n generalizing x with
  | zero => exact (List.not_mem_nil h).elim
  | succ n ih =>
    rw [visits] at h
    rcases List.mem_cons.mp h with rfl|a
    · exact .start
    cases e : D x with
    | stop => rw [e] at a; exact (List.not_mem_nil a).elim
    | fork k p c =>
      rw [e] at a
      obtain ⟨i,_,u⟩ := List.mem_flatMap.mp a
      exact (Seen.child .start e i).trans (ih u)

theorem Sized.visits_length (s : Sized D w) (fuel : w x < n) :
    (visits D n x).length = (run D n x).nodes := by
  induction n generalizing x with
  | zero => exact (not_lt.mpr (s.nonneg x) (by simpa using fuel)).elim
  | succ n ih =>
    have p := s.falls x
    rw [visits,run]
    cases e : D x with
    | stop => rfl
    | fork k a c =>
      rw [e,Instruction.decreases] at p
      rw [Nat.cast_succ] at fuel
      have h (i : Fin k) := ih (x := c i) (by linarith [p i,log_pos a])
      simp only [Instruction.expand,Search.nodes,List.length_cons,
        List.length_flatMap,h]
      rw [← List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange,add_comm]

theorem Sized.visits_iff (s : Sized D w) (fuel : w x < n) :
    y ∈ visits D n x ↔ Seen D x y := by
  refine ⟨visited,fun e => ?_⟩
  have path : ∃ j, w y < (j:ℕ) ∧ ∀ z ∈ visits D j y, z ∈ visits D n x := by
    induction e with
    | start => exact ⟨n,fuel,fun _ a => a⟩
    | @child t k h c a u i ih =>
      obtain ⟨j,v,r⟩ := ih
      cases j with
      | zero => exact (not_lt.mpr (s.nonneg t) (by simpa using v)).elim
      | succ j =>
        have p := s.falls t
        rw [u,Instruction.decreases] at p
        rw [Nat.cast_succ] at v
        refine ⟨j,by linarith [p i,log_pos h],?_⟩
        intro z y
        apply r z
        rw [visits,u]
        exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨i,List.mem_finRange _,y⟩)
  obtain ⟨j,h,r⟩ := path
  cases j with
  | zero => exact (not_lt.mpr (s.nonneg y) (by simpa using h)).elim
  | succ j => exact r _ (by rw [visits]; exact List.mem_cons_self)

end QIso.Stack

