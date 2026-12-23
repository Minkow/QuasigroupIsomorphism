import Quasigroup.ClusterUniform

/-! Charge the actual affine-agreement constant. The squared order estimates use only the logarithm of d and the bit length of the exponent. -/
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

theorem factor_bound (sz : S.n ≤ 4*(d:ℝ)^2)
    (s : d+2 ≤ 2^T) (m : S.L ≤ T) (t : 2 ≤ T) : S.factor ≤ 2048*T := by
  have e : (d:ℝ)+2 ≤ (2:ℝ)^T := by exact_mod_cast s
  have w : S.n+2 ≤ (2:ℝ)^(2*T+2) := calc
    _ ≤ 4*((d:ℝ)+2)^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) d]
    _ ≤ 4*((2:ℝ)^T)^2 := by gcongr
    _ = _ := by rw [pow_add,mul_comm 2 T,pow_mul]; ring
  have j := (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2)
    (show 0 < S.n+2 by linarith [S.base])).mpr
    (show S.n+2 ≤ 2^((2*T+2:ℕ) : ℝ) by rwa [Real.rpow_natCast])
  push_cast at j
  unfold Scale.factor
  linarith [show (2:ℝ) ≤ T by exact_mod_cast t,show (S.L:ℝ) ≤ T by exact_mod_cast m]

def lossBits (T e : ℕ) := e+3+(22+10*e)*(2048*T)

theorem loss_upper {v : ℝ} {e : ℕ} (c : S.factor ≤ 2048*T)
    (value : ((2:ℝ)^e)⁻¹ ≤ v) :
    lossFactor S v ≤ (2:ℝ)^lossBits T e := by
  have vpos : 0 < v := lt_of_lt_of_le (by positivity) value
  have inv : v⁻¹ ≤ (2:ℝ)^e := inv_le_of_inv_le₀ (by positivity) value
  have a : 8/(3*v) ≤ (2:ℝ)^(e+3) := calc
    _ ≤ 8/v := div_le_div_of_nonneg_left (by norm_num) vpos (by linarith)
    _ ≤ 8*2^e := by rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left inv (by norm_num)
    _ = _ := by rw [pow_add]; ring
  have b : 4096*(2/v)^10 ≤ (2:ℝ)^(22+10*e) := calc
    _ ≤ (4096:ℝ)*(2*2^e)^10 := by rw [div_eq_mul_inv]; gcongr
    _ = _ := by rw [mul_pow,pow_add,mul_comm 10 e,pow_mul]; ring
  have r : (4096*(2/v)^10)^S.factor ≤ ((2:ℝ)^(22+10*e))^(2048*T) := calc
    _ ≤ ((2:ℝ)^(22+10*e))^S.factor := Real.rpow_le_rpow (by positivity) b S.pos
    _ ≤ ((2:ℝ)^(22+10*e))^((2048*T:ℕ):ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) (by push_cast; exact c)
    _ = _ := Real.rpow_natCast _ _
  rw [lossBits,pow_add,pow_mul]
  exact mul_le_mul a r (by positivity) (by positivity)

end Paper
end QIso.Cluster

