import Quasigroup.MiddleUnits
import Quasigroup.ThinningFuel

/-! Reserve a name for every restart and one more for the final pointed construction. The estimate is uniform for W as large as the allowance. -/
noncomputable section
set_option autoImplicit false
namespace QIso.Middle
open Finset
universe u v w i t
variable {W g a b j k s d l m p r : ℕ}
open Forecast
variable {η ζ : ℝ} {M : ℝ}
open Thinning Filter

def Reserve (W g l m : ℕ) := (l+m+2)*W^10 ≤ g

theorem cap_large : ∀ᶠ d : ℕ in atTop, 5*(priceCap d)^2 ≤ d := by
  filter_upwards [Cluster.Paper.limit (by norm_num : (0.1:ℝ) < 1) 5] with d v
  have q : (priceCap d:ℝ) ≤ (d:ℝ)^(0.05:ℝ) := Nat.floor_le (by positivity)
  rw [Real.rpow_one,show (0.1:ℝ) = 0.05*(2:ℕ) by norm_num,
    Real.rpow_mul_natCast (by positivity)] at v
  exact_mod_cast (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) q 2)
    (by norm_num : (0:ℝ) ≤ 5)).trans v.le

theorem cap_power (d0 : 1 ≤ d) (v : W ≤ allowance d) : W^42 ≤ priceCap d := by
  have a : (W:ℝ) ≤ (d:ℝ)^(0.000001:ℝ) :=
    (Nat.cast_le.mpr v).trans (Nat.floor_le (by positivity))
  apply Nat.le_floor
  rw [Nat.cast_pow]
  apply (pow_le_pow_left₀ (Nat.cast_nonneg _) a _).trans
  rw [← Real.rpow_mul_natCast (by positivity)]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast d0) (by norm_num)

theorem reserve (q : 5*(priceCap d)^2 ≤ d) (w : 1 ≤ W)
    (u : W^42 ≤ priceCap d) (v : l ≤ priceCap d) :
    Reserve W (scale W d) l (restarts W) := by
  have a := (Nat.pow_le_pow_right w (by decide : 26 ≤ 42)).trans u
  have b := (Nat.pow_le_pow_right w (by decide : 16 ≤ 42)).trans u
  have c : 1 ≤ priceCap d := (Nat.pow_pos w).trans_le u
  unfold Reserve scale restarts
  apply (Nat.le_div_iff_mul_le (Nat.pow_pos w)).mpr
  rw [mul_assoc,← pow_add,show 10+16=26 by rfl]
  have t : l+2*W^16+2 ≤ 5*priceCap d := by omega
  exact (Nat.mul_le_mul t a).trans (by rw [mul_assoc,← sq]; exact q)

theorem uniform :
    ∀ᶠ d : ℕ in atTop, ∀ W : ℕ, 1048576 ≤ W → W ≤ allowance d →
      ∀ l : ℕ, l ≤ priceCap d →
        Width W (scale W d) ∧ Reserve W (scale W d) l (restarts W) := by
  filter_upwards [cap_large,eventually_ge_atTop 1] with d h v
  intro W a b l u
  have w : 1 ≤ W := by omega
  have y := reserve h w (cap_power v b) u
  exact ⟨⟨a,(Nat.mul_pos (by omega : 0 < l+restarts W+2) (Nat.pow_pos w)).trans_le y⟩,y⟩

end QIso.Middle

