import Quasigroup.CorrectSize
import Quasigroup.CorrectRecover

/-! Uniform estimates for the frame count and coefficient sweep. This estimates the specified finite comparison grid and any fixed power of its size. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Correct
open Finset Distance
universe u v w i j t
variable {m n r T d k : ℕ} [NeZero n]

open Filter Forecast

theorem spare :
    ∀ᶠ d : ℕ in atTop, ∀ T : ℕ, 1 ≤ T → (T:ℝ) ≤ (d:ℝ)^(0.000001:ℝ) →
      (rows T (slots d):ℝ) ≤ (d:ℝ)^(0.001:ℝ) := by
  filter_upwards [enough,compare (by norm_num : (0.0008:ℝ) < 0.001)
    (by norm_num) 1] with d h b
  intro T pos u
  rw [slots_eq]
  have y : rows T (budget d + 1) ≤ T*rows T (budget d + 1) :=
    Nat.le_mul_of_pos_left _ pos
  have v := h T u
  unfold Enough at v
  change 1 * finalBits d ≤ _ at b
  exact (Nat.cast_le.mpr (y.trans (show T*rows T (budget d+1) ≤
    ⌊(d:ℝ)^(0.001:ℝ)⌋₊ by omega))).trans (Nat.floor_le (by positivity))

theorem arithmetic {G D t a b : ℝ} (g : 1 ≤ G) (small : G^2 ≤ D)
    (na : 0 ≤ a) (nb : 0 ≤ b)
    (t0 : t ≤ G) (a0 : a ≤ G) (b0 : b ≤ G) :
    t*D*(b+2)+t*((b+b*b)*a+2*b) ≤ 7*D*G^2 := by
  have c : 0 ≤ G := by linarith
  have e : 0 ≤ D := (sq_nonneg _).trans small
  calc
    _ ≤ G*D*(G+2)+G*((G+G*G)*G+2*G) := by gcongr
    _ ≤ 7*D*G^2 := by
      have h : G ≤ D := by nlinarith
      have y : 1 ≤ D := by linarith
      nlinarith [mul_le_mul_of_nonneg_right small (sq_nonneg G),
        mul_le_mul_of_nonneg_right h (sq_nonneg G),
        mul_le_mul_of_nonneg_right y (sq_nonneg G),
        mul_le_mul_of_nonneg_left (show G ≤ G^2 by nlinarith) e]

theorem digit_estimate :
    ∀ᶠ d : ℕ in atTop, ∀ T : ℕ, 1 ≤ T → (T:ℝ) ≤ (d:ℝ)^(0.000001:ℝ) →
      (digits T d (slots d) (rows T (slots d)):ℝ) ≤ 7*(d:ℝ)^(1.002:ℝ) := by
  filter_upwards [eventually_ge_atTop 1,spare] with d hd s
  intro T pos u
  have g : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have b := s T pos u
  have a : (slots d:ℝ) ≤ (d:ℝ)^(0.001:ℝ) :=
    (Nat.cast_le.mpr (show slots d ≤ rows T (slots d) by
      have y := step_size pos (slots d); omega)).trans b
  have c : ((d:ℝ)^(0.001:ℝ))^2 ≤ (d:ℝ) := by
    rw [← Real.rpow_mul_natCast (by positivity)]
    exact Real.rpow_le_self_of_one_le g (by norm_num)
  have j := u.trans (Real.rpow_le_rpow_of_exponent_le g
    (by norm_num : (0.000001:ℝ) ≤ 0.001))
  unfold digits
  push_cast
  refine (arithmetic (Real.one_le_rpow g (by norm_num)) c
    (by positivity) (by positivity) j a b).trans_eq ?_
  have j' : (d:ℝ)^(1.002:ℝ) = (d:ℝ)*((d:ℝ)^(0.001:ℝ))^2 := by
    rw [← Real.rpow_mul_natCast (by positivity),show (1.002:ℝ) = 1+0.001*((2:ℕ):ℝ) by
      norm_num,Real.rpow_add (by positivity),Real.rpow_one]
  rw [j',mul_assoc]

end QIso.Correct

