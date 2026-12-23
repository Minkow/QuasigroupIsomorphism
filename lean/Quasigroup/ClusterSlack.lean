import Quasigroup.ClusterLoss
import Quasigroup.ClusterScale

/-! The explicit loss is below the margin for the dyadic agreement threshold, uniformly in the growing number of types. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Cluster
open Finset
universe u v w t s i j
namespace Paper
open Filter Sampler
variable {d T p : ℕ}
open Energy
variable {G : Type u} [AddCommGroup G] [Fintype G] {S : Scale G}

def needed (d T : ℕ) := lossBits T (inputBits d T) + sparsity d

theorem needed_bound (hd : 1 ≤ (d:ℝ)) (w : (T:ℝ) ≤ (d:ℝ)^(0.000001:ℝ)) :
    (needed d T : ℝ) ≤ 210000*(d:ℝ)^(0.018001:ℝ) := by
  have a := input_bound hd w
  have y := Real.one_le_rpow hd (by norm_num : (0:ℝ) ≤ 0.018)
  have b : (sparsity d:ℝ) ≤ (d:ℝ)^(0.018:ℝ) :=
    sparse_bound.trans (Real.rpow_le_rpow_of_exponent_le hd (by norm_num))
  have c : (d:ℝ)^(0.018:ℝ) ≤ (d:ℝ)^(0.018001:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hd (by norm_num)
  have z : (22+10*(inputBits d T:ℝ))*(2048*T) ≤ 208896*(d:ℝ)^(0.018001:ℝ) := calc
    _ ≤ (102*(d:ℝ)^(0.018:ℝ))*(2048*(d:ℝ)^(0.000001:ℝ)) :=
      mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left w (by norm_num))
        (by positivity) (by positivity)
    _ = 208896*((d:ℝ)^(0.018:ℝ)*(d:ℝ)^(0.000001:ℝ)) := by ring
    _ = _ := by rw [← Real.rpow_add (by positivity)]; norm_num
  unfold needed lossBits
  push_cast
  linarith

theorem reserve :
    ∀ᶠ d : ℕ in atTop, ∀ T : ℕ, (T:ℝ) ≤ (d:ℝ)^(0.000001:ℝ) →
      (needed d T : ℝ) < (d:ℝ)^(0.02:ℝ) ∧ needed d T ≤ densityBits d := by
  filter_upwards [eventually_ge_atTop 1,
    limit (by norm_num : (0.018001:ℝ) < 0.02) 210000] with d e g
  intro T w
  have h : 1 ≤ (d:ℝ) := by exact_mod_cast e
  have v := (needed_bound h w).trans_lt g
  exact ⟨v,Nat.le_floor (v.le.trans (Real.rpow_le_rpow_of_exponent_le h (by norm_num)))⟩

theorem enough [Fact (Nat.Prime p)] (base : p ≤ 2^T) (c : S.factor ≤ 2048*T)
    (s : needed d T ≤ densityBits d) :
    lossFactor S (gridValue (ZMod p) (Fin (side d)) (rho d)) *
      ((2:ℝ)^densityBits d)⁻¹ ≤ rho d := by
  have h := loss_upper c (grid_floor (d := d) base)
  generalize lossFactor S (gridValue (ZMod p) (Fin (side d)) (rho d)) = A at h ⊢
  rw [← div_eq_mul_inv,rho,← one_div]
  rw [div_le_div_iff₀ (pow_pos (by norm_num : (0:ℝ) < 2) (densityBits d))
    (pow_pos (by norm_num : (0:ℝ) < 2) (sparsity d)),one_mul]
  refine (mul_le_mul_of_nonneg_right h (by positivity)).trans ?_
  rw [← pow_add]
  exact pow_le_pow_right₀ (by norm_num) s

end Paper
end QIso.Cluster

