import Quasigroup.ClusterUniform

/-! Grid parameters with floors. The row count for the density argument differs from the box length used to detect rank packings. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Cluster
open Finset
universe u v w t s i j
namespace Paper
open Filter Sampler
variable {d T p : ℕ}

def side (d : ℕ) := ⌊(d:ℝ)^((1:ℝ)/256)⌋₊
def sparsity (d : ℕ) := ⌊(d:ℝ)^(0.01:ℝ)⌋₊
def inputBits (d T : ℕ) := 4*side d^2*(sparsity d+T)
def rho (d : ℕ) := ((2:ℝ)^sparsity d)⁻¹
def tau (d : ℕ) (η : ℝ) := ((2:ℝ)^(η*d/2))⁻¹

variable (hd : 1 ≤ (d:ℝ)) (w : (T:ℝ) ≤ (d:ℝ)^(0.000001:ℝ))
include hd

theorem side_bound : (side d : ℝ) ≤ (d:ℝ)^(0.004:ℝ) :=
  (Nat.floor_le (by positivity : 0 ≤ (d:ℝ)^((1:ℝ)/256))).trans
    (Real.rpow_le_rpow_of_exponent_le hd (by norm_num))

omit hd in
theorem sparse_bound : (sparsity d : ℝ) ≤ (d:ℝ)^(0.01:ℝ) :=
  Nat.floor_le (by positivity)

theorem side_pos : 0 < side d := Nat.floor_pos.mpr (Real.one_le_rpow hd (by norm_num))

include w in
theorem input_bound : (inputBits d T : ℝ) ≤ 8*(d:ℝ)^(0.018:ℝ) := by
  have u : (T:ℝ) ≤ (d:ℝ)^(0.01:ℝ) :=
    w.trans (Real.rpow_le_rpow_of_exponent_le hd (by norm_num))
  have v := side_bound hd
  have r := sparse_bound (d := d)
  unfold inputBits
  push_cast
  calc
    _ ≤ 4*((d:ℝ)^(0.004:ℝ))^2*((d:ℝ)^(0.01:ℝ)+(d:ℝ)^(0.01:ℝ)) := by gcongr
    _ = 8*(((d:ℝ)^(0.004:ℝ))^2*(d:ℝ)^(0.01:ℝ)) := by ring
    _ = _ := by rw [← Real.rpow_mul_natCast (by positivity),← Real.rpow_add (by positivity)]
                norm_num

omit hd in
theorem grid_floor [Fact (Nat.Prime p)] (base : p ≤ 2^T) :
    ((2:ℝ)^inputBits d T)⁻¹ ≤ Energy.gridValue (ZMod p) (Fin (side d)) (rho d) := by
  have t : (p:ℝ) ≤ (2:ℝ)^T := by exact_mod_cast base
  rw [Energy.gridValue,ZMod.card,Fintype.card_fin,inputBits,mul_comm (4*side d^2),
    pow_mul,← inv_pow,pow_add,mul_inv,rho,div_eq_mul_inv]
  apply pow_le_pow_left₀ (by positivity)
  exact mul_le_mul_of_nonneg_left (by
    simpa only [one_div] using one_div_le_one_div_of_le
      (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) t) (by positivity)

end Paper
end QIso.Cluster

