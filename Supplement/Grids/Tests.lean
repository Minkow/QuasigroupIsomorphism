import Quasigroup.InputGrid

/-!
# Short-circuit tests with charges

A passing test pays its full charge. A failing test may stop before
reaching that charge. The next test is suspended until the first passes.
-/
set_option autoImplicit false
namespace QIso.Supplement.Grids

structure Test where
  ok : Bool
  spent : ℕ

namespace Test

def atom (a : Bool) : Test := ⟨a,1⟩

def add (c : ℕ) (a : Test) : Test := ⟨a.ok,c + a.spent⟩

def next (a : Test) (b : Unit → Test) : Test :=
  if a.ok then add a.spent (b ()) else a

def scan {α : Type*} (f : α → Test) : List α → Test
  | [] => ⟨true,0⟩
  | i :: is => next (f i) fun _ => scan f is

def every {n : ℕ} (f : Fin n → Test) := scan f (List.finRange n)

end Test

structure Judges (a : Test) (P : Prop) (k : ℕ) : Prop where
  correct : a.ok = true ↔ P
  limit : a.spent ≤ k
  full : a.ok = true → a.spent = k

namespace Judges
open Test
variable {a : Test} {P Q : Prop} {k l n : ℕ}

theorem congr (h : Judges a P k) (e : P ↔ Q) : Judges a Q k :=
  ⟨h.correct.trans e,h.limit,h.full⟩

theorem atom_test (P : Prop) [Decidable P] : Judges (atom (decide P)) P 1 :=
  ⟨decide_eq_true_iff,le_rfl,fun _ => rfl⟩

theorem add (c : ℕ) (h : Judges a P k) : Judges (Test.add c a) P (c+k) :=
  ⟨h.correct,Nat.add_le_add_left h.limit _,fun t => congrArg (c+·) (h.full t)⟩

theorem next {b : Unit → Test} (h : Judges a P k) (g : Judges (b ()) Q l) :
    Judges (Test.next a b) (P ∧ Q) (k+l) := by
  unfold Test.next
  split
  · rename_i t
    rw [h.full t]
    exact (g.add k).congr (and_iff_right (h.correct.mp t)).symm
  rename_i t
  exact ⟨iff_of_false t (fun u => t (h.correct.mpr u.1)),
    h.limit.trans (Nat.le_add_right _ _),fun u => (t u).elim⟩

theorem scan {α : Type*} {f : α → Test} {p : α → Prop}
    (h : ∀ i, Judges (f i) (p i) k) (xs : List α) :
    Judges (Test.scan f xs) (∀ i ∈ xs, p i) (xs.length*k) := by
  induction xs with
  | nil => simp only [Test.scan,List.length_nil,Nat.zero_mul]; exact ⟨by simp,le_rfl,fun _ => rfl⟩
  | cons i xs ih =>
    rw [Test.scan,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact ((h i).next (b := fun _ => Test.scan f xs) ih).congr List.forall_mem_cons.symm

theorem every {f : Fin n → Test} {p : Fin n → Prop}
    (h : ∀ i, Judges (f i) (p i) k) :
    Judges (Test.every f) (∀ i, p i) (n*k) := by
  simpa only [Test.every,List.length_finRange,List.mem_finRange,forall_const] using
    scan h (List.finRange n)

end Judges
end QIso.Supplement.Grids
