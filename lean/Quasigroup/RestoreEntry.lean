import Mathlib.Data.List.Basic

/-! A lower-arity restriction carries its own domain. The evaluator inspects graphs in source order, including graphs that also contain correctly predicted points. -/
set_option autoImplicit false
namespace QIso.Restore
universe u v w t

structure Entry (A : Type u) (Z : Type v) where
  D : Type u
  read : A → D
  write : D → A
  value : D → Z

variable {A : Type u} {Z : Type v}
  (l : List (Entry A Z)) (p f : A → Z)

def Entry.Hit (g : Entry A Z) (x : A) := g.write (g.read x) = x
def Entry.Correct (g : Entry A Z) (f : A → Z) := ∀ y, g.value y = f (g.write y)

def Catches := ∀ x, p x ≠ f x → ∃ g ∈ l, g.Hit x
def Sound := ∀ g ∈ l, g.Correct f

variable [DecidableEq A]

def first (x : A) := l.find? fun g => decide (g.write (g.read x) = x)
def run (x : A) :=
  match first l x with
  | none => p x
  | some g => g.value (g.read x)

theorem none_iff (x : A) :
    first l x = none ↔ ∀ g ∈ l, ¬ g.Hit x := by
  simp only [first,List.find?_eq_none,decide_eq_true_eq,Entry.Hit]

theorem selected {x : A} {g : Entry A Z} (a : first l x = some g) :
    g ∈ l ∧ g.Hit x := by
  unfold first at a
  have t := List.find?_some a
  rw [decide_eq_true_eq] at t
  exact ⟨List.mem_of_find?_eq_some a,t⟩

theorem exact_iff (r : Sound l f) : run l p = f ↔ Catches l p f := by
  constructor
  · intro e x v
    cases w : first l x with
    | none =>
      have := congrFun e x
      rw [run,w] at this
      exact (v this).elim
    | some g => exact ⟨g,selected l w⟩
  intro h
  funext x
  rw [run]
  cases w : first l x with
  | none =>
    by_contra t
    obtain ⟨g,a,b⟩ := h x t
    exact (none_iff l x).mp w g a b
  | some g =>
    obtain ⟨a,b⟩ := selected l w
    exact (r g a _).trans (congrArg f b)

end QIso.Restore

