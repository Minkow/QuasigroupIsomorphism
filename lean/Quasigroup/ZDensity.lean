import Quasigroup.ZReady
import Quasigroup.Uniform

/-! Derive the actual density threshold from d=log₂ n and a single
floor. The local geometry uses only ε ≤ 1/15. -/
noncomputable section
set_option autoImplicit false
namespace QIso.Geometry.ZScale
open Filter
variable {z n m : ℕ} {ε : ℝ}

def exponent (n : ℕ) (ε : ℝ) := ⌊(Real.logb 2 n)^ε⌋₊

structure Ready (n z : ℕ) : Prop where
  largeZ : large z
  lowerN : 2 ≤ n
  fit : (z:ℝ)^15 ≤ Real.logb 2 n

theorem exponent_fits (hn : 2 ≤ n) (he : ε ≤ 1/15) :
    (exponent n ε : ℝ)^15 ≤ Real.logb 2 n := by
  have d := Entropy.Window.lg_ge hn
  have pos : 0 < Real.logb 2 n := by linarith
  have e : (exponent n ε : ℝ) ≤ (Real.logb 2 n)^ε := Nat.floor_le (by positivity)
  refine (pow_le_pow_left₀ (by positivity) e 15).trans ?_
  rw [← Real.rpow_mul_natCast pos.le]
  exact (Real.rpow_le_rpow_of_exponent_le d (by norm_num; linarith : ε * (↑(15:ℕ)) ≤ 1)).trans_eq
    (Real.rpow_one _)

theorem eventually_ready (hp : 0 < ε) (he : ε ≤ 1/15) :
    ∀ᶠ n : ℕ in atTop, Ready n (exponent n ε) := by
  have g := ((tendsto_rpow_atTop hp).comp
    ((Real.tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)).comp tendsto_natCast_atTop_atTop))
  filter_upwards [g.eventually (eventually_ge_atTop ((10^36:ℕ):ℝ)),
    eventually_ge_atTop (2:ℕ)] with n h hn
  exact ⟨Nat.le_floor h,hn,exponent_fits hn he⟩

theorem Ready.density_bound (h : Ready n z) : 2000*(z:ℝ)^13 ≤ Real.logb 2 n * density z := by
  have p : (0:ℝ) < z := by exact_mod_cast h.largeZ.pos
  have r : (8000:ℝ) ≤ z :=
    by exact_mod_cast (show 8000 ≤ z from le_trans (by decide) h.largeZ)
  rw [density,mul_one_div,le_div_iff₀ (by positivity)]
  calc
    _ = 8000*(z:ℝ)^14 := by ring
    _ ≤ (z:ℝ) * (z:ℝ)^14 := mul_le_mul_of_nonneg_right r (by positivity)
    _ = (z:ℝ)^15 := by ring
    _ ≤ _ := h.fit

theorem Ready.enough_points (h : Ready n z) (marker : (n:ℝ)^density z ≤ m) :
    (bound z * z^12)^(100*z^12) ≤ m := by
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n from lt_of_lt_of_le (by decide) h.lowerN)
  have e : (2:ℝ)^((2000*z^13:ℕ):ℝ) ≤ (2:ℝ)^(Real.logb 2 n * density z) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by exact_mod_cast h.density_bound)
  rw [Real.rpow_natCast,Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
    Real.rpow_logb (by norm_num) (by norm_num) hn] at e
  exact (width z).trans (by exact_mod_cast e.trans marker)

end QIso.Geometry.ZScale
