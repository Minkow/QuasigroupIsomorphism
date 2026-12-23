import Quasigroup.MiddleConditions
import Quasigroup.MiddleReserve

/-! A reserve covers both the unary small-set test and the final annihilator test, including one new target point. -/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise
namespace QIso.Concentration
open Finset Entropy
universe u v w i j t
open Middle
variable {p W g d k a l m : ℕ} {η ζ : ℝ} (h : Conditions W g d η)
variable (r : Reserve W g l m)

include r h in
theorem price : l+2 ≤ g ∧ (l+1+1)*W^10 ≤ g := by
  have b : (l+1+1)*W^10 ≤ g := (Nat.mul_le_mul_right _ (show l+1+1 ≤ l+m+2 by omega)).trans r
  exact ⟨(Nat.le_mul_of_pos_right _ (Nat.pow_pos h.one)).trans b,b⟩

include h in
theorem sufficient (prime : p ≤ 2^W) (q : (l+1)*W^10 ≤ g) :
    p^(W*l) ≤ 2^g := by
  apply (Nat.pow_le_pow_left prime _).trans
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  rw [← mul_assoc,← sq,mul_comm]
  exact (Nat.mul_le_mul (Nat.le_succ _) (Nat.pow_le_pow_right h.one (by decide))).trans q

include h r in
theorem room_before : (l+1)*W^10 ≤ g :=
  (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans (price h r).2

include h r in
theorem room_after (prime : p ≤ 2^W) :
    (l+1+1)*W^10 ≤ d ∧ p^(W*(l+1)) ≤ 2^g :=
  ⟨(price h r).2.trans h.bottom,sufficient h prime (price h r).2⟩

end QIso.Concentration

