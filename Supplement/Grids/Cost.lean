import Supplement.Grids.Run
import Supplement.AllOrders.Threshold

/-!
# Absorbing both shape and cancellation checks

The original coefficient already pays for a square in the input order.
We keep that coefficient and include the two array scans by a constant
factor. At order one the logarithm vanishes and the leading factor
still pays for validation.
-/
noncomputable section
set_option autoImplicit false
namespace QIso.Supplement.Grids
open AllOrders KnownBoard
variable {n k : ℕ}

theorem two_le_coefficient : (2:ℝ) ≤ Rebuilt.coefficient 40 := by
  have h : 0 ≤ ShearBill.coefficient 2 (BatchFee.step 40) := by
    unfold ShearBill.coefficient PositionScan.extra PositionScan.coefficient
    positivity
  unfold Rebuilt.coefficient
  linarith [Nat.cast_nonneg (α := ℝ) Agenda.coeff]

theorem log_le (hn : 0 < n) : Real.logb 2 n ≤ KnownBoard.exponent n Rebuilt.saving := by
  rcases lt_or_ge n 2 with a|a
  · have u : n = 1 := by omega
    rw [u,Nat.cast_one,Real.logb_one]
    exact Cut.power_pos (by decide)
  have z := Entropy.Window.lg_ge a
  exact (Real.rpow_one _).symm.le.trans (Real.rpow_le_rpow_of_exponent_le z
    (by norm_num [Rebuilt.saving] : (1 : ℝ) ≤ 2 - Rebuilt.saving))

theorem square_le (D : Cut k) (hn : 0 < n) : (n : ℝ)^2 ≤ D.bound n := by
  apply le_trans _ (D.large_bound hn)
  calc
    (n : ℝ)^2 = (2:ℝ)^(2 * Real.logb 2 n) := by
      rw [two_mul,Real.rpow_add (by norm_num),Real.rpow_logb
        (by norm_num) (by norm_num) (Nat.cast_pos.mpr hn),pow_two]
    _ ≤ Rebuilt.limit n 40 Rebuilt.saving := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      exact (mul_le_mul_of_nonneg_left (log_le hn) (by norm_num : (0:ℝ) ≤ 2)).trans
        (mul_le_mul_of_nonneg_right two_le_coefficient (Cut.power_pos hn))

theorem grids_le (D : Cut k) (hn : 0 < n) :
    ((2*cost n : ℕ) : ℝ) ≤ 20*D.bound n := by
  have a : (1:ℝ) ≤ n := by exact_mod_cast hn
  have b : (n : ℝ) ≤ (n : ℝ)^2 := by nlinarith
  unfold cost
  push_cast
  linarith [square_le D hn]

theorem bound {α : Type} (f : Engine n α) {b : ℝ} (pay : ∀ P Q, ((f P Q).2 : ℝ) ≤ b)
    (hp : 0 ≤ b) (D E : Input.Grid) :
    ((run f D E).2 : ℝ) ≤ ((2*cost n : ℕ) : ℝ) + b := by
  by_cases h : Input.Valid n D ∧ Input.Valid n E
  · rw [valid f h]
    exact (Nat.cast_add _ _).le.trans (add_le_add le_rfl (pay _ _))
  rw [invalid f h]
  exact (Nat.cast_le.mpr (pair_spec D E).limit).trans (le_add_of_nonneg_right hp)

end QIso.Supplement.Grids
