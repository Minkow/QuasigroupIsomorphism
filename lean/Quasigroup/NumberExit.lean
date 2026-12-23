import Quasigroup.NumberBudget

/-! Verify the actual candidate inequalities for a single point and for the ordered independent list, including all prior target prefixes. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Numbering
open Finset Cluster
universe u v w i j s t
namespace Paper
open Filter
variable {T d p r b : ℕ} {η : ℝ}
variable (h : Fits T d r η)
include h

theorem small_length : (r:ℝ) ≤ η*d := by
  have e : r ≤ extra T d :=
    h.rank.trans ((Nat.le_mul_of_pos_left _ (by have a := h.types; omega : 0 < T)).trans
      (Nat.le_add_left _ _))
  exact (Nat.cast_le.mpr e).trans h.room.le

theorem usable (base : 2 ≤ p) :
    1 ≤ cutoff p d ∧ p^r ≤ cutoff p d + 1 := by
  have a : 0 < rankCut d := h.positive.trans_le h.rank
  have b : 2 ≤ p^rankCut d := base.trans (Nat.le_self_pow a.ne' _)
  have c := Nat.pow_le_pow_right (show 0 < p by omega) h.rank
  unfold cutoff
  omega

theorem low_log {n : ℕ} (u : n ≤ r) :
    prefixBits T + (matrixBits T*n + T*rankCut d) ≤ extra T d := by
  have v := prefix_le h.types n (u.trans h.few)
  rw [mul_comm] at v
  unfold extra
  omega

theorem point_budget (m : p ≤ 2^T) {n : ℕ} (u : n ≤ r) :
    ((2^prefixBits T*((2^matrixBits T)^n*cutoff p d):ℕ) : ℝ) < 2^(η*d) := by
  have z : cutoff p d ≤ 2^(T*rankCut d) := by
    rw [pow_mul]
    exact (Nat.sub_le _ _).trans (Nat.pow_le_pow_left m _)
  have k : 2^prefixBits T*((2^matrixBits T)^n*cutoff p d) ≤ 2^extra T d := by
    apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ z)).trans
    rw [← pow_mul,← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (low_log h u)
  apply (Nat.cast_le.mpr k).trans_lt
  push_cast
  rw [← Real.rpow_natCast]
  exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) h.room

theorem long_budget :
    ((2^prefixBits T*(2^d*(2^matrixBits T)^r):ℕ) : ℝ) < 2^(2*η*d*r) := by
  rw [← pow_mul,← pow_add,← pow_add]
  push_cast
  rw [← Real.rpow_natCast]
  apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
  have v := low_log h le_rfl
  have a : prefixBits T + matrixBits T*r ≤ extra T d := by omega
  have y := (Nat.cast_le (α := ℝ) |>.mpr a).trans_lt h.room
  have l : 1 ≤ (r:ℝ) := by exact_mod_cast h.positive
  have u : 0 ≤ η*d := (Nat.cast_nonneg _).trans h.room.le
  push_cast at y ⊢
  linarith [mul_le_mul_of_nonneg_left l u,mul_le_mul_of_nonneg_right h.many
    (Nat.cast_nonneg d),Nat.cast_nonneg (α := ℝ) d]

end Paper
end QIso.Numbering

