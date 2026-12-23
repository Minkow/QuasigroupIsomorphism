import Quasigroup.Basic
import Quasigroup.Merge
import Quasigroup.Search
import Mathlib.Data.List.FinRange

/-!
# An executable reference procedure

This is an exhaustive specification for the small-order base case. It does
not implement the fast local step. Filtering the complete list also gives a
checkable specification for a projected set of answers.
-/
set_option autoImplicit false

namespace QIso
namespace Table
open Equiv
variable {n : ℕ} (P Q : Table (Fin n))

def candidates (n : ℕ) : List (Perm (Fin n)) := permsOfList (List.finRange n)

theorem candidates_length (n : ℕ) : (candidates n).length = n.factorial := by
  simp [candidates, length_permsOfList]

theorem candidate (e : Perm (Fin n)) : e ∈ candidates n :=
  mem_permsOfList_of_mem fun _ _ => List.mem_finRange _

/-- Transporting an arbitrary fixed extra predicate is allowed here. -/
def solutionsWhere (extra : Perm (Fin n) → Bool) : List (Perm (Fin n)) :=
  (candidates n).filter fun e => extra e &&
    decide (∀ x y, e (P.mul x y) = Q.mul (e x) (e y))

theorem solutionsWhere_iff (extra : Perm (Fin n) → Bool) (e : Perm (Fin n)) :
    e ∈ P.solutionsWhere Q extra ↔ extra e = true ∧ P.Iso Q e := by
  simp [solutionsWhere, candidate, Iso]

def solutions := P.solutionsWhere Q (fun _ => true)

@[simp] theorem solution_iff (e : Perm (Fin n)) :
    e ∈ P.solutions Q ↔ P.Iso Q e := by simp [solutions, solutionsWhere_iff]

theorem enumeration_valid :
    (Search.leaf (P.solutions Q)).Valid (P.Iso Q) :=
  Search.Valid.terminal _ _ (P.solution_iff Q)

/-- A redundant generating list, suitable for the constant-size base case. -/
def generators := P.solutions P

theorem generates : Subgroup.closure {e | e ∈ P.generators} = P.aut := by
  have h : {e | e ∈ P.generators} = (P.aut : Set (Perm (Fin n))) := by
    ext e
    exact P.solution_iff P e
  rw [h, Subgroup.closure_eq]

def result : Option (Perm (Fin n) × List (Perm (Fin n))) :=
  (P.solutions Q).head?.map fun e => (e, P.generators)

theorem reject_iff : P.result Q = none ↔ ¬ ∃ e, P.Iso Q e := by
  rw [← P.enumeration_valid Q |>.rejection]
  simp [result, Search.empty]

theorem result_correct {e : Perm (Fin n)} {L : List (Perm (Fin n))}
    (h : P.result Q = some (e, L)) :
    P.Iso Q e ∧ Subgroup.closure {g | g ∈ L} = P.aut ∧
    ∀ f, P.Iso Q f ↔ f ∈ coset e (Subgroup.closure {g | g ∈ L}) := by
  cases hL : P.solutions Q with
  | nil => simp [result, hL] at h
  | cons g gs =>
    simp [result, hL] at h
    obtain ⟨rfl, rfl⟩ := h
    have he := (P.solution_iff Q _).mp (by rw [hL]; exact List.mem_cons_self)
    refine ⟨he, P.generates, fun f => ?_⟩
    rw [P.generates, P.iso_coset Q he f, mem_coset]
    rfl

end Table
end QIso
