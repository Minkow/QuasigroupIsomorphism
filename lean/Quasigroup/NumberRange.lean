import Quasigroup.NumberSizes

/-! Uniformly bound the persistent prefix budget before any batch of graph names is selected. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Numbering
open Finset Cluster
universe u v w i j s t
namespace Paper
open Filter
variable {T d p r b : ℕ} {η : ℝ}

theorem prefix_limit :
    ∀ᶠ d : ℕ in atTop, ∀ T : ℕ, (T:ℝ) ≤ (d:ℝ)^(0.000001:ℝ) →
      (prefixBits T : ℝ) ≤ (d:ℝ)^(0.00004:ℝ) := by
  filter_upwards [Cluster.Paper.limit (by norm_num : (0.00002:ℝ) < 0.00004) (2^20),
    eventually_ge_atTop 1] with d v e
  intro T w
  have h : 0 < (d:ℝ) := Nat.cast_pos.mpr e
  unfold prefixBits
  push_cast
  rw [mul_pow]
  refine le_trans ?_ v.le
  rw [show (0.00002:ℝ)=0.000001*(20:ℕ) by norm_num,Real.rpow_mul_natCast h.le]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) w _) (by positivity)

theorem prefix_le (h : 2 ≤ T) (r : ℕ) (w : r ≤ 2*T) :
    r*matrixBits T ≤ prefixBits T := calc
  _ ≤ (2*T)*(2*T)^10 := Nat.mul_le_mul_right _ w
  _ = (2*T)^11 := by ring
  _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide : 11 ≤ 20)

theorem parameter (h : 2 ≤ T) (w : 1 ≤ η*T) :
    0 < η ∧ 0 < lengthCap η ∧ lengthCap η ≤ 2*T ∧ 2 ≤ η*lengthCap η := by
  have y : 0 < (T:ℝ) := Nat.cast_pos.mpr (by omega)
  have z : 0 < η := lt_of_mul_lt_mul_right (by linarith : 0*(T:ℝ) < η*T) y.le
  refine ⟨z,Nat.ceil_pos.mpr (by positivity),Nat.ceil_le.mpr ?_,?_⟩
  · rw [div_le_iff₀ z]
    push_cast
    linarith
  rw [mul_comm]
  exact (div_le_iff₀ z).mp (Nat.le_ceil _)

theorem scale (hd : 1 ≤ (d:ℝ))
    (w : (prefixBits T:ℝ) ≤ (d:ℝ)^(0.00004:ℝ)) :
    2*T ≤ rankCut d ∧ (rankCut d:ℝ) ≤ 2*(d:ℝ)^(0.52:ℝ) := by
  have q := Real.one_le_rpow hd (by norm_num : 0 ≤ (0.52:ℝ))
  have v := w.trans (Real.rpow_le_rpow_of_exponent_le hd (by norm_num : (0.00004:ℝ) ≤ 0.52))
  have a : (prefixBits T:ℝ) ≤ (rankCut d : ℝ) := v.trans (Nat.le_ceil _)
  constructor
  · have e : 2*T ≤ prefixBits T := Nat.le_self_pow (by decide) _
    exact e.trans (by exact_mod_cast a)
  unfold rankCut
  linarith [Nat.ceil_lt_add_one (show (0:ℝ) ≤ (d:ℝ)^(0.52:ℝ) by positivity)]

end Paper
end QIso.Numbering

