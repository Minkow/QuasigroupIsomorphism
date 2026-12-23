import Quasigroup.PrimeCutsParameters
import Quasigroup.CornerPigeon

/-! The global order bound pays for the central-cover parameter, while the product of vector-space sizes pays the subgroup index. All divisions here are integer divisions. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.PrimeCuts
open Clifford
universe u v w
variable {d z L A c l : ℕ}
set_option maxHeartbeats 480000

namespace Parameters
variable (P : Parameters c d z L A)
include P

theorem ratio : A*d^2*10 ≤ ((rankCut d z-10)/8)^2 * allowance A z := by
  have h := P.high
  have small : rankCut d z ≤ 16*((rankCut d z-10)/8) := by omega
  have size := (rounded (d := d) P.positive).1.trans (Nat.mul_le_mul_right _ small)
  calc
    _ ≤ A*((16*((rankCut d z-10)/8))*z)^2*10 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left size _))
    _ = _ := by unfold allowance; ring

theorem exponent_price : exponent (L*d) (rankCut d z) * (L*d) ≤ 2*L*d^2 / z := by
  have k := P.low
  have e := log_monotone P.order
  have t : exponent (L*d) (rankCut d z) + 2 ≤ 2 * rankCut d z := by
    unfold exponent; omega
  have b := Nat.mul_le_mul_right z t
  rw [add_mul,mul_assoc 2 (rankCut d z)] at b
  have a := (rounded (d := d) P.positive).2
  have y : exponent (L*d) (rankCut d z) * z ≤ 2*d := by omega
  apply (Nat.le_div_iff_mul_le P.positive).mpr
  calc
    _ = exponent (L*d) (rankCut d z) * z * (L*d) := by ring
    _ ≤ 2*d*(L*d) := Nat.mul_le_mul_right _ y
    _ = _ := by ring

theorem number {s : ℕ} (b : rankCut d z * s ≤ L*d) : s ≤ L*z := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < rankCut d z by have := P.high; omega)
  exact b.trans ((Nat.mul_le_mul_left L (rounded P.positive).1).trans_eq (by ring))

theorem fields {s : ℕ} (b : s ^ rankCut d z ≤ 2^(L*d)) : s ≤ 2^(L*z) := by
  apply (Nat.pow_le_pow_iff_left (show rankCut d z ≠ 0 by have := P.high; omega)).mp
  rw [←pow_mul]
  exact b.trans (Nat.pow_le_pow_right (by decide)
    ((Nat.mul_le_mul_left L (rounded P.positive).1).trans_eq (by ring)))

end Parameters

theorem classes (b : ℕ) : Corners.classCap b ≤ 3*(b+1)^2 := by
  unfold Corners.classCap
  nlinarith

end QIso.PrimeCuts

