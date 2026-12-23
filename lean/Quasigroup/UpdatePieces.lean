import Quasigroup.ClosureUpdate

/-! Counting the terms of a round at the previous round's values. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Updates
open Finset
universe v
variable {X : Type v} [DecidableEq X] [Fintype X] {A : Finset X} {C s : ℕ}
    {F : Rows X} {U : Updates X}

def tiny (C s : ℕ) (F : Rows X) :=
  ∀ T : Finset X, T.card ≤ s → (F T).card ≤ C^(T.card+1)

def gapFibres (A : Finset X) (C s : ℕ) (F : Rows X) :=
  ∀ T : Finset X, T.card < s → ∀ y : X, Gap A.card C (T.card+1) (traceFiber A F T y).card

omit [Fintype X] [DecidableEq X] in
theorem tiny.le (h : tiny C s F) (hc : 0 < C) {S : Finset X} (cap : S.card ≤ s) :
    (F S).card ≤ C^(s+1) :=
  (h S cap).trans (Nat.pow_le_pow_right hc (Nat.succ_le_succ cap))

omit [Fintype X] in
theorem forward_cost (h : ∀ x y, (U.thirds x y).card ≤ 3*C) (I : Finset X) :
    (U.forward I).card ≤ I.card * (I.card * (3*C)) :=
  card_biUnion_le_card_mul _ _ _ (fun x _ => card_biUnion_le_card_mul _ _ _ (fun y _ => h x y))

omit [Fintype X] in
theorem squeeze_cost (hc : 0 < C) (h : tiny C s F) (S : Finset X) :
    (squeeze s F S).card ≤ (F S).card * C^(s+1) := by
  rw [squeeze]
  split
  next lt =>
    exact card_biUnion_le_card_mul _ _ _ fun x _ =>
      h.le hc ((card_insert_le x S).trans lt)
  · simp

theorem wide_cost (hc : 0 < C) (hm : 0 < A.card) (h : tiny C s F) (S : Finset X) :
    (large A C s F S).card ≤ C^(2*S.card+4) := by
  unfold large
  split
  next lt =>
    let B := univ.filter fun y => A.card ≤ C^(S.card+2)*(traceFiber A F S y).card
    have he (x : X) (_ : x ∈ A) :
        (B.filter (fun y => x ∈ traceFiber A F S y)).card ≤ C^(S.card+2) := by
      have small := h (insert x S) ((card_insert_le _ _).trans lt)
      have span : B.filter (fun y => x ∈ traceFiber A F S y) ⊆ F (insert x S) := fun _ hz =>
        (mem_filter.mp (mem_filter.mp hz).2).2
      exact (card_le_card span).trans (small.trans
        (Nat.pow_le_pow_right hc (Nat.succ_le_succ (card_insert_le _ _))))
    have d := double_count B A (traceFiber A F S) (fun _ _ => filter_subset _ _)
      (u := A.card) (k := C^(S.card+2)) (fun _ hy => (mem_filter.mp hy).2) he
    apply Nat.le_of_mul_le_mul_left _ hm
    refine d.trans_eq ?_
    rw [show 2*S.card+4 = S.card+2+(S.card+2) by omega,pow_add]
    ring
  · simp

omit [Fintype X] in
theorem small_cost (hc : 0 < C) (h : gapFibres A C s F) (S : Finset X) (y : X) :
    (small A C s F S y).card ≤ C^(s+1) := by
  rw [small]
  split
  next e =>
    have low := (h S e.1 y).resolve_right e.2.not_ge
    exact low.trans (Nat.pow_le_pow_right hc (Nat.succ_le_succ e.1))
  · simp

omit [Fintype X] in
theorem backward_cost (hc : 0 < C) (h : gapFibres A C s F) (S : Finset X) :
    (backward A C s F S).card ≤ S.card * (C^(s+1) + C^(s+1)) := by
  exact card_biUnion_le_card_mul _ _ _ fun y _ =>
    (card_union_le _ _).trans (Nat.add_le_add (small_cost hc h _ y) (small_cost hc h _ y))

end QIso.Geometry.Updates
