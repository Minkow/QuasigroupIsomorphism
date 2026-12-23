import Quasigroup.StackRunner

/-! Reachability is defined directly by the compiled instructions, including a step to a child whose own list of successors is empty. -/
noncomputable section
set_option autoImplicit false
namespace QIso.Stack
universe u v w
open Finset
variable {X : Type u} {Y : Type v} {D : Script X Y} {x y z : X}

inductive Seen (D : Script X Y) (x : X) : X → Prop
  | start : Seen D x x
  | child {y : X} {k : ℕ} {h : 0 < k} {c : Fin k → X} (a : Seen D x y)
      (e : D y = .fork k h c) (i : Fin k) : Seen D x (c i)

def Instruction.next (P : X → Prop) : Instruction X Y → Prop
  | .stop _ => True
  | .fork _ _ c => ∀ i, P (c i)

theorem Seen.invariant (m : Seen D x y) (P : X → Prop) (start : P x)
    (step : ∀ z, P z → (D z).next P) : P y := by
  induction m with
  | start => exact start
  | @child z k h c _ e i ih =>
    have t := step z ih
    rw [e] at t
    exact t i

theorem Seen.trans (a : Seen D x y) (b : Seen D y z) : Seen D x z := by
  induction b with
  | start => exact a
  | child _ h i ih => exact ih.child h i

theorem Seen.issued {n : ℕ} {r : Y} (h : (run D n x).accepts r) :
    ∃ y, Seen D x y ∧ D y = .stop (some r) := by
  induction n generalizing x with
  | zero => exact (List.not_mem_nil h).elim
  | succ n ih =>
    rw [run] at h
    cases e : D x with
    | stop w =>
      rw [e,Instruction.expand,Search.accepts] at h
      cases w with
      | none => exact (List.not_mem_nil h).elim
      | some q =>
        obtain rfl := List.mem_singleton.mp h
        exact ⟨x,.start,e⟩
    | fork k p c =>
      rw [e,Instruction.expand,Search.accepts] at h
      obtain ⟨i,v⟩ := h
      obtain ⟨y,t,u⟩ := ih v
      exact ⟨y,(Seen.child .start e i).trans t,u⟩

end QIso.Stack

