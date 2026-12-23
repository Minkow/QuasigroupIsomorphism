import Quasigroup.MillerLocal

/-! A refutation is a preorder stream of three kinds of local instructions. A split carries no arity, since all unoccupied images must be visited in the fixed input order. -/
set_option autoImplicit false
namespace QIso.Refute
open Miller Equiv Finset
universe u v
variable {α : Type u} {n k b : ℕ}

inductive Token (α : Type u)
  | clash
  | force (i j : α)
  | split (i : α)

abbrev Code (α : Type u) := List (Token α)
abbrev Parser (α : Type u) := Code α → Option (Code α)

def all (p : α → Parser α) : List α → Parser α
  | [],w => some w
  | x::xs,w => (p x w).bind (all p xs)

theorem every {p : α → Parser α} {l : List α} {v w : Code α}
    (e : all p l v = some w) : ∀ x ∈ l, ∃ a b, p x a = some b := by
  induction l generalizing v with
  | nil => simp
  | cons y l ih =>
    rw [all] at e
    cases h : p y v with
    | none => rw [h] at e; contradiction
    | some t =>
      rw [h] at e
      intro x a
      rcases List.mem_cons.mp a with rfl|u
      · exact ⟨_,_,h⟩
      exact ih e _ u

theorem concat {p : α → Parser α} {t : α → Code α} (l : List α)
    (ok : ∀ x, ∀ w, p x (t x ++ w) = some w) (w : Code α) :
    all p l (l.flatMap t ++ w) = some w := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.flatMap_cons,List.append_assoc,all,ok]
    exact ih

end QIso.Refute

