import Mathlib.Data.Finset.Card

/-! Repeat a step until the first equality. A finite ambient set
gives a safe fuel even when the step makes arbitrary choices. -/
set_option autoImplicit false
namespace QIso.Soluble
open Finset
universe v
variable {X : Type v} [DecidableEq X] (f : Finset X → Finset X)

def growSet : ℕ → Finset X → Finset X
  | 0, a => a
  | n+1, a => let b := f a; if b = a then a else growSet n b

theorem stable_growth {D : Finset X} (P : Finset X → Prop)
    (ok : ∀ a, P a → a ⊆ D) (more : ∀ a, P a → a ⊆ f a)
    (stay : ∀ a, P a → P (f a)) {a : Finset X} (ha : P a) (n : ℕ)
    (room : D.card ≤ a.card+n) :
    P (growSet f n a) ∧ f (growSet f n a) = growSet f n a := by
  induction n generalizing a with
  | zero =>
    refine ⟨ha,Finset.eq_of_subset_of_card_le (more _ ha) ?_ |>.symm⟩
    exact (card_le_card (ok _ (stay _ ha))).trans room
  | succ n ih =>
    rw [growSet]
    split
    · exact ⟨ha,by assumption⟩
    rename_i ne
    have larger := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨more a ha,Ne.symm ne⟩)
    exact ih (stay _ ha) (by omega)

theorem growth_invariant (P : Finset X → Prop) (step : ∀ a, P a → P (f a))
    {a : Finset X} (ha : P a) (n : ℕ) : P (growSet f n a) := by
  induction n generalizing a with
  | zero => exact ha
  | succ n ih =>
    rw [growSet]
    split
    · exact ha
    exact ih (step _ ha)

end QIso.Soluble
