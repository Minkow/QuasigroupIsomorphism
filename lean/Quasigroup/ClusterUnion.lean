import Quasigroup.ClusterValid

/-! All defect points, dual points and frequent offsets over a batch fit the one-point exit threshold, even after projection. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Cluster
open Finset
universe u v w t s i j
namespace Paper
open Filter Sampler
variable {d T p : ℕ}

def groups (T : ℕ) := 2^((2*T)^5) * T
def badCap (p T d : ℕ) := p^width T * (centerBound p T d)^4

variable {η : ℝ} (h : Valid T d η) (m : p ≤ 2^T)
include h m

theorem total_bad :
    (groups T : ℝ)*badCap p T d < (2:ℝ)^(η*d/2) := by
  have a : groups T * badCap p T d < 2^listCost T d := by
    rw [groups,badCap,← mul_assoc]
    exact small_union m
  have u := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (show (listCost T d : ℝ) ≤ η*d/2 by linarith [h.short,Nat.cast_nonneg (α := ℝ) (densityBits d)])
  rw [Real.rpow_natCast] at u
  exact lt_of_lt_of_le (by exact_mod_cast a) u

theorem total_offsets (pos : 0 < p) :
    (groups T : ℝ)*(p^width T:ℕ)*((2:ℝ)^densityBits d/tau d η) < (2:ℝ)^(η*d) := by
  have v : 0 < centerBound p T d := by unfold centerBound; positivity
  have a : groups T * p^width T ≤ 2^listCost T d := by
    apply le_trans _ (small_union m).le
    exact Nat.le_mul_of_pos_right _ (Nat.pow_pos v)
  have q : (groups T:ℝ)*(p^width T:ℕ)*(2:ℝ)^densityBits d < 2^(η*d/2) := by
    have c := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ) < 2) h.short
    rw [Real.rpow_add (by norm_num),Real.rpow_natCast,Real.rpow_natCast] at c
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast a :
      (groups T:ℝ)*(p^width T:ℕ) ≤ (2:ℝ)^listCost T d) (by positivity)).trans_lt c
  rw [tau,div_inv_eq_mul,← mul_assoc]
  apply (mul_lt_mul_of_pos_right q (by positivity : 0 < (2:ℝ)^(η*d/2))).trans_eq
  rw [← Real.rpow_add (by norm_num),add_halves]

end Paper
end QIso.Cluster

