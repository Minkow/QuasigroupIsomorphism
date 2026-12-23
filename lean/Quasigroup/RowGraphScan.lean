import Quasigroup.RowGraphExpand

/-! Count every inspected set of pairs and every ordered multiplication in a successful guard, including the last expansion when the relation has stopped growing. -/
set_option autoImplicit false
namespace QIso.RowGraph
open Glue Equiv Function
universe u v w
variable {α : Type u} {β : Type v} {γ : Type w}
    (P : Table α) (Q : Table β) (e : α ≃ β) (A : Set α)
set_option maxHeartbeats 2800000
open Finset
variable [Fintype α] [DecidableEq α] [DecidableEq β]
    (ink : α → β → Bool) (S : Finset (α × β))
open BatchSeed Glue.Grow

structure Result where
  yes : Bool
  checks : ℕ
  products : ℕ
deriving Repr, DecidableEq

def scan : ℕ → Finset (α × β) → Result
  | 0, _ => ⟨false,0,0⟩
  | i+1, T =>
    if safe ink T then
      let U := expand (pair P Q) T
      if U = T then ⟨true,1,T.card^2⟩
      else
        let r := scan i U
        ⟨r.yes,r.checks+1,r.products+T.card^2⟩
    else ⟨false,1,0⟩

theorem exact (i : ℕ) (h : Fintype.card α < S.card+i) :
    (scan P Q ink i S).yes = true ↔
      Valid (fun x y => ink x y = true) ((pair P Q).gen ↑S) := by
  induction i generalizing S with
  | zero =>
    refine iff_of_false Bool.false_ne_true ?_
    intro v
    have t := small S (restrict ((pair P Q).seed _) v).1
    omega
  | succ i ih =>
    by_cases b : safe ink S = true
    · rw [scan,if_pos b]
      dsimp only
      by_cases e : expand (pair P Q) S = S
      · rw [if_pos e,stop P Q S e]
        exact iff_of_true rfl ((safe_iff ink S).mp b)
      rw [if_neg e,←span P Q S]
      exact ih _ (by have := grows P Q S e; omega)
    rw [scan,if_neg b]
    exact iff_of_false Bool.false_ne_true (fun v => b
      ((safe_iff ink S).mpr (restrict ((pair P Q).seed _) v)))

end QIso.RowGraph

