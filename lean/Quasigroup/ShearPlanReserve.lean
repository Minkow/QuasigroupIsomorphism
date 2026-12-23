import Quasigroup.PositionScanUnits
import Quasigroup.FlagRunMargin

/-! The complete filtration, including every intermediate board, fits under the same exponent used for the other terminal calls. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.ShearPlan
set_option maxHeartbeats 790000

open PositionScan FlagRun
variable {x n : ℕ}

theorem square (p : 0 < x) : x^2 ≤ size x * units x := by
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_pow,Nat.cast_mul]
  have h : 0 < (x:ℝ) := by exact_mod_cast p
  calc
    (x:ℝ)^2 = (x:ℝ)^σ * (x:ℝ)^((2:ℝ)-σ) := by
      rw [← Real.rpow_add h,add_sub_cancel,Real.rpow_two]
    _ ≤ _ := mul_le_mul (Nat.le_ceil _) (Nat.le_ceil _) (by positivity) (by positivity)

variable (r : FlagRun.Room x (size x))
include r

theorem width : size x ≤ x :=
  (Nat.le_self_pow (by decide : 10 ≠ (0 : ℕ)) _).trans r.large

theorem positions : (configure x n (size x)).cap ≤ units x := by
  have b : 864 ≤ size x := le_trans (by decide : 864 ≤ 34000) r.base
  have m : size x ^ 6 ≤ x := (Nat.pow_le_pow_right r.pos (by decide : 6 ≤ 10)).trans r.large
  apply Nat.le_of_mul_le_mul_left _ r.pos
  calc
    _ ≤ size x * (864*size x^4*x) := Nat.mul_le_mul_left _ r.terminal
    _ ≤ size x * (size x*size x^4*x) := by gcongr
    _ = size x^6*x := by ring
    _ ≤ x*x := Nat.mul_le_mul_right _ m
    _ ≤ _ := by rw [←sq]; exact square (r.pos.trans_le (width r))

end QIso.ShearPlan

