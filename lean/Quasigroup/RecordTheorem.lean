import Quasigroup.RecordBudget

/-! The record reduction with its two oracle specifications and
the full generator-coset answer. -/
set_option autoImplicit false
namespace QIso.Records
open Short Schreier Glue
universe u v w
variable {G : Type u} [Group G]
variable {X : Type v} [MulAction G X]

variable [Finite G] [DecidableEq X] (T : Procedures G X) (A B : List X) (r : G) (S : List G)
  {a b k d z : ℕ}

theorem reduction (hz : 0 < z) (bound : 100*(a+1)*(b+1)*z ≤ k)
    (large : 2*(b+1)*z ≤ d)
    (order : Nat.card (groupOf S) ≤ 2^(a*d*d))
    (left : A.length ≤ 2^(b*d)) (right : B.length ≤ 2^(b*d))
    (exact : Exact T (2^((b+k)*d))) :
    let R := solve T A B (2^(k*d)) r S (a*d/k)
    (reply R.answer).Correct (fun g => g ∈ coset r (groupOf S) ∧ Maps A.toFinset B.toFinset g) ∧
    R.nodes + R.comparisons ≤ 2^(d*d/z) ∧ R.leaves ≤ 2^(d*d/(100*z)) := by
  have hk : 0 < k := lt_of_lt_of_le (by positivity) bound
  have fit : A.length*2^(k*d) ≤ 2^((b+k)*d) := by
    rw [Nat.add_mul,pow_add]
    exact Nat.mul_le_mul_right _ left
  have valid : Exact T (A.length*2^(k*d)) :=
    ⟨exact.compare,fun U D inv size => exact.colors U D inv (size.trans fit)⟩
  exact ⟨solved T A B _ r S valid _ (order.trans_lt (depth hk)),
    calls (solve_cost _ _ _ _ _ _ _) right (Nat.div_mul_le_self _ _) hz bound large⟩

end QIso.Records
