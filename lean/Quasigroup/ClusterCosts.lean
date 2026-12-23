import Quasigroup.ClusterInteger

/-! Bound the logarithmic cost using the ceiling in the radius and the actual growing type parameter. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Cluster
open Finset
universe u v w t s i j
namespace Paper
open Filter Sampler
variable {d T p : ℕ}

variable (hd : 1 ≤ (d:ℝ)) (w : (T:ℝ) ≤ (d:ℝ)^(0.000001:ℝ))
include hd w

omit w in
theorem ceil_bound : (radius d : ℝ) ≤ 2*(d:ℝ)^(0.5:ℝ) := by
  have one := Real.one_le_rpow hd (by norm_num : 0 ≤ (0.5:ℝ))
  unfold radius
  linarith [Nat.ceil_lt_add_one (show 0 ≤ (d:ℝ)^(0.5:ℝ) by positivity)]

theorem span_budget : (spanCost T d : ℝ) ≤ 513*(d:ℝ)^(0.500005:ℝ) := by
  have e := mul_le_mul (pow_le_pow_left₀ (by positivity) w 5)
    (ceil_bound hd) (by positivity) (by positivity)
  have v : ((d:ℝ)^(0.000001:ℝ))^5 * (2*(d:ℝ)^(0.5:ℝ)) = 2*(d:ℝ)^(0.500005:ℝ) := by
    rw [mul_left_comm,← Real.rpow_mul_natCast (by positivity),← Real.rpow_add (by positivity)]
    norm_num
  rw [v] at e
  unfold spanCost width
  push_cast
  linarith [Real.one_le_rpow hd (show (0:ℝ) ≤ 0.500005 by norm_num)]

theorem list_budget : (listCost T d : ℝ) ≤ 1537*(d:ℝ)^(0.500005:ℝ) := by
  have z : (T:ℝ)^10 ≤ (d:ℝ)^(0.500005:ℝ) := by
    apply (pow_le_pow_left₀ (by positivity) w 10).trans
    rw [← Real.rpow_mul_natCast (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le hd (by norm_num)
  unfold listCost
  push_cast
  rw [mul_pow]
  linarith [span_budget hd w]

theorem plan_budget : (planCost T d : ℝ) ≤ 4617*(d:ℝ)^(1.500006:ℝ) := by
  have e : (d:ℝ)*T ≤ (d:ℝ)^(1.000001:ℝ) := by
    apply (mul_le_mul_of_nonneg_left w (Nat.cast_nonneg _)).trans_eq
    rw [show (1.000001:ℝ) = 1+0.000001 by norm_num,Real.rpow_add (by positivity),Real.rpow_one]
  have v : 2*(d:ℝ)*T+1 ≤ 3*(d:ℝ)^(1.000001:ℝ) := by
    linarith [Real.one_le_rpow hd (show 0 ≤ (1.000001:ℝ) by norm_num)]
  unfold planCost
  push_cast
  calc
    _ ≤ 3*(d:ℝ)^(1.000001:ℝ)*(3*(513*(d:ℝ)^(0.500005:ℝ))) :=
      mul_le_mul v (mul_le_mul_of_nonneg_left (span_budget hd w) (by norm_num))
        (by positivity) (by positivity)
    _ = 4617*((d:ℝ)^(1.000001:ℝ)*(d:ℝ)^(0.500005:ℝ)) := by ring
    _ = _ := by rw [← Real.rpow_add (by positivity)]; norm_num

end Paper
end QIso.Cluster

