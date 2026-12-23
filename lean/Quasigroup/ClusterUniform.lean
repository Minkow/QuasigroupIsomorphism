import Quasigroup.ClusterCosts

/-! Uniform estimates for the complete batch of small lists and every fixed power of the description count. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Cluster
open Finset
universe u v w t s i j
namespace Paper
open Filter Sampler
variable {d T p : ℕ}

theorem limit {a b : ℝ} (h : a < b) (c : ℝ) :
    ∀ᶠ d : ℕ in atTop, c*(d:ℝ)^a < (d:ℝ)^b := by
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_rpow_atTop (sub_pos.mpr h) |>.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_gt_atTop c)] with d hd v
  have hp : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  refine (mul_lt_mul_of_pos_right v (by positivity : 0 < (d:ℝ)^a)).trans_eq ?_
  change (d:ℝ)^(b-a)*(d:ℝ)^a = _
  rw [← Real.rpow_add hp,sub_add_cancel]

theorem uniform (k : ℕ) :
    ∀ᶠ d : ℕ in atTop, ∀ T : ℕ, (T:ℝ) ≤ (d:ℝ)^(0.000001:ℝ) →
      (listCost T d : ℝ) < (d:ℝ)^(0.52:ℝ) ∧
      (planCost T d : ℝ)*k ≤ (d:ℝ)^(1.65:ℝ) := by
  filter_upwards [eventually_ge_atTop 1,limit (by norm_num : (0.500005:ℝ) < 0.52) 1537,
    limit (by norm_num : (1.500006:ℝ) < 1.65) (4617*k)] with d hd u v
  have hp : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  intro T w
  refine ⟨(list_budget hp w).trans_lt u,?_⟩
  exact (mul_le_mul_of_nonneg_right (plan_budget hp w) (Nat.cast_nonneg _)).trans
    (by linarith)

theorem room_for_work (k : ℕ) :
    ∀ᶠ d : ℕ in atTop, ∀ T : ℕ, (T:ℝ) ≤ (d:ℝ)^(0.000001:ℝ) →
    ∀ q : ℕ, q ≤ 2^planCost T d → (q:ℝ)^k ≤ 2^((d:ℝ)^(1.65:ℝ)) := by
  filter_upwards [uniform k] with d h
  intro T w q bound
  have z := Nat.cast_le (α := ℝ) |>.mpr (Nat.pow_le_pow_left bound k)
  rw [← pow_mul] at z
  push_cast at z
  apply z.trans
  rw [← Real.rpow_natCast,Nat.cast_mul]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (h T w).2

theorem below_threshold :
    ∀ᶠ d : ℕ in atTop, ∀ T : ℕ, (T:ℝ) ≤ (d:ℝ)^(0.000001:ℝ) →
    ∀ η : ℝ, 1 ≤ η*T →
      (listCost T d : ℝ) + densityBits d < η*d/2 := by
  filter_upwards [uniform 1,eventually_ge_atTop 1,limit (by norm_num :
    (0.520001:ℝ) < 1) 4] with d h hd y
  have hp : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  intro T w η a
  have u : (densityBits d : ℝ) ≤ (d:ℝ)^(0.52:ℝ) :=
    (Nat.floor_le (by positivity : 0 ≤ (d:ℝ)^(0.04:ℝ))).trans
      (Real.rpow_le_rpow_of_exponent_le hp (by norm_num))
  have t : 0 < (T:ℝ) := by
    by_contra! e
    rw [le_antisymm e (Nat.cast_nonneg _),mul_zero] at a
    norm_num at a
  have c : 4*(d:ℝ)^(0.52:ℝ)*T < η*d*T := calc
    _ ≤ 4*(d:ℝ)^(0.52:ℝ)*(d:ℝ)^(0.000001:ℝ) :=
      mul_le_mul_of_nonneg_left w (by positivity)
    _ < (d:ℝ) := by
      rw [mul_assoc,← Real.rpow_add (by positivity)]
      norm_num at y ⊢
      exact y
    _ ≤ η*d*T := by nlinarith [mul_le_mul_of_nonneg_right a (Nat.cast_nonneg d)]
  linarith [(lt_of_mul_lt_mul_right c t.le), (h T w).1]

end Paper
end QIso.Cluster

