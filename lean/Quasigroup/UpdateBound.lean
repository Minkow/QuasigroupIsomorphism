import Quasigroup.RoundBound

/-! The gap test excludes the large endpoint after every update. -/
noncomputable section
set_option autoImplicit false
namespace QIso.Geometry.Updates
open Finset
universe v
variable {X : Type v} [DecidableEq X] [Fintype X] {A : Finset X} {C s : ℕ}
    {F : Rows X} {U : Updates X} {i : ℕ}

omit [Fintype X] in
theorem init_bound (U : Updates X) (hc : 2 ≤ C) (s : ℕ) : tiny C s U.start := by
  intro T _
  apply (card_insert_le _ _).trans
  induction T.card with
  | zero => simp; omega
  | succ i ih =>
    rw [pow_succ]
    have hi := Nat.mul_le_mul ih hc
    omega

theorem next_bound (hc : 10 ≤ C) (hs : 3 ≤ s) (hm : (C*s)^(100*s) ≤ A.card)
    (thirds : ∀ x y, (U.thirds x y).card ≤ 3*C) (h : tiny C s F)
    (test : U.tested A C s F) : tiny C s (U.next A C s F) := by
  intro T size
  have c : C ≤ C*s := Nat.le_mul_of_pos_right _ (by omega)
  have small := round_bound hc hs hm thirds h test size
  apply (test.2 _ size).2.2.resolve_right
  have lt : C^(T.card+1) * (U.next A C s F T).card < A.card := by
    refine lt_of_le_of_lt (Nat.mul_le_mul (Nat.pow_le_pow_left c _) small) ?_
    rw [← pow_add]
    exact (Nat.pow_lt_pow_right (by omega) (by omega)).trans_le hm
  exact lt.not_ge

theorem stages (hc : 10 ≤ C) (hs : 3 ≤ s) (hm : (C*s)^(100*s) ≤ A.card)
    (thirds : ∀ x y, (U.thirds x y).card ≤ 3*C)
    (test : ∀ t < i, U.tested A C s (U.run A C s t)) :
    tiny C s (U.run A C s i) := by
  induction i with
  | zero => exact U.init_bound (by omega) s
  | succ i ih =>
    rw [step]
    exact next_bound hc hs hm thirds (ih (fun t ht => test t (by omega))) (test i (by omega))

end QIso.Geometry.Updates
