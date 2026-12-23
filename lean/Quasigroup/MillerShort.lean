import Quasigroup.MillerCorrect

/-! All surviving states have short generating lists. This includes every stored result of a recursive call and does not require a successful comparison at the root. -/
set_option autoImplicit false
namespace QIso.Miller
open Finset Equiv Short Schreier Glue Soluble
universe u v w
variable {α : Type u} [DecidableEq α] [Fintype α] {P Q : Table α}
  {x y z : α} {f : Perm α} {n k b : ℕ}
namespace Order
variable (d : Order α) (P Q : Table α) (nextStep : Partial α → Report α)
  (s : Partial α)

def Tiny (v : Report α) := ∀ r L, v.state = some (r,L) → 2^L.length ≤ Nat.card (groupOf L)

omit [DecidableEq α] [Fintype α] in
theorem none_small (α : Type u) : Tiny (rejected α) := by
  intro r L e
  cases e

theorem leaf_small : Tiny (s.leaf P Q) := by
  unfold Partial.leaf
  split
  · split
    · intro r L e
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj e)
      exact Nat.card_pos
    exact none_small _
  exact none_small _

theorem gather_small (l : List (Report α)) : Tiny (d.gather l) := by
  intro r L e
  change shrink (Sims.member d.list d.list.length) (Soluble.gather l).state =
    some (r,L) at e
  cases h : (Soluble.gather l).state with
  | none => rw [h] at e; cases e
  | some p =>
    rw [h] at e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj e)
    exact Short.short (Sims.faithful d.full) _

omit [Fintype α] in
theorem offer_small (ok : ∀ t, Tiny (nextStep t)) (hx : x ∉ s.keys) (y : α) :
    Tiny (offer nextStep s hx y) := by
  unfold offer
  split
  · exact ok _
  exact none_small _

theorem small (k : ℕ) : Tiny (d.search P Q k s) := by
  induction k generalizing s with
  | zero => exact leaf_small _ _ _
  | succ k ih =>
    rw [search,step]
    split
    · cases d.next P s.keys with
      | done => exact leaf_small _ _ _
      | product => exact offer_small _ s ih _ _
      | root => exact d.gather_small _
    exact none_small _

end Order

end QIso.Miller

