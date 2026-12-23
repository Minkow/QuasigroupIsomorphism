import Quasigroup.SweepIssue
import Quasigroup.SweepFold

/-! The exact program with all root-image and comparison calls retained. Every child starts at the single joined, compressed output of the previous position. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Sweep
open Short Schreier Glue Equiv Finset
universe u v w t
variable {G : Type u} [Group G] {X : Type v} {Y : Type w}
  {L : List G} {s : State G}
open Grow
variable {α : Type u} [Fintype α] {A B : Set α}
  {P Q : Table α} {f : Perm α}
open Geometry Follow
variable {S T : Finset α} {H : Stage P} {K : Stage Q}
variable {H' : Stage P} {K' : Stage Q} {o : Sheet H K}
open Agenda
variable {I : Type v}
namespace Names
variable (o : Sheet H K) (a : Ink α) (src : I → H.Orbits) (dst : I → K.Orbits)
  {n : ℕ}

def measured (l : List I) : Trace α (Sheet (portion H src l) (portion K dst l)) :=
  match l with
  | [] => Problem.repeated o _ a (nil H src).symm
  | i::l => (measured l).next fun b =>
      Problem.charged b (point H src i) (inserting H src l i (point_in H src i)) _ a

theorem measured_eq (l : List I) :
    (measured o a src dst l).value = walk o a src dst l := by
  induction l with
  | nil => exact Problem.repeated_eq _ _ _ _
  | cons i l ih => simp only [measured,walk,Trace.next,Problem.charged_eq,ih]

variable (l : List I) (span : (portion H src l).S = H'.S) (K' : Stage Q)

def evaluate := (measured o a src dst l).next fun b => Problem.repeated b K' a span

theorem evaluate_eq : (evaluate o a src dst l span K').value = finish o a src dst l span K' := by
  simp only [evaluate,finish,Trace.next,Problem.repeated_eq,measured_eq]

theorem measured_cost (high : Fintype.card α ≤ n) :
    let t := measured o a src dst l
    t.tries ≤ l.length*n ∧ t.log.length ≤ l.length*(n*(n+2))+1 := by
  induction l with
  | nil =>
    obtain ⟨v,e⟩ := Problem.inspect_cost o (portion K dst []) a
    dsimp only [List.length_nil]
    rw [Nat.zero_mul,Nat.zero_mul]
    exact ⟨v.le,e⟩
  | cons i l ih =>
    have h := Problem.bill_cost (measured o a src dst l).value (point H src i)
      (H' := portion H src (i::l)) (inserting H src l i (point_in H src i))
      (portion K dst (i::l)) a high
    dsimp only [measured,Trace.next,Problem.charged,Problem.issue,List.length_cons]
    rw [List.length_append,Nat.succ_mul,Nat.succ_mul]
    exact ⟨Nat.add_le_add ih.1 h.1,by
      rw [add_right_comm _ _ 1]
      exact Nat.add_le_add ih.2 h.2⟩

end Names

end QIso.Sweep

