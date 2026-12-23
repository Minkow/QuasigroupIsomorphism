import Quasigroup.PrimeCutsRoom

/-! Absolute powers for all numerical reserves in the support argument. The intermediate exponents also control the size of the position set. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.PrimeCuts
open Module Subgroup Tensor Tensor.Problem Clifford Finest Isolation
universe u v w
variable {d z L A H c t W : ℕ}
set_option maxHeartbeats 460000

variable (base : 43 ≤ t) (ll : L ≤ t) (aa : A ≤ t) (zz : z ≤ t) (ww : W ≤ t)
include base aa zz

theorem allowance_scale : allowance A z + 1 ≤ t^6 := by
  have gt : 0 < t := by omega
  calc
    _ ≤ 2560*t*t^2+1 := Nat.add_le_add_right (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ aa) (Nat.pow_le_pow_left zz 2)) _
    _ ≤ 2561*t^3 := by have b : 1 ≤ t^3 := Nat.pow_pos gt; nlinarith
    _ ≤ t^3*t^3 := Nat.mul_le_mul_right _
      ((by decide : 2561 ≤ 43^3).trans (Nat.pow_le_pow_left base _))
    _ = t^6 := by ring

include ll

theorem recursion_scale : recursion L A z ≤ t^62 := by
  have gt : 0 < t := by omega
  have a : L*z*(3*(allowance A z+1)^2)+1 ≤ t^15 := by
    calc
      _ ≤ t*t*(3*(t^6)^2)+1 := Nat.add_le_add_right (Nat.mul_le_mul
        (Nat.mul_le_mul ll zz) (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_left (allowance_scale base aa zz) _))) _
      _ = 3*t^14+1 := by ring
      _ ≤ 4*t^14 := by have h : 1 ≤ t^14 := Nat.pow_pos gt; omega
      _ ≤ t*t^14 := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  apply le_trans (Nat.mul_le_mul (show 81 ≤ t^2 from (by decide : 81 ≤ 43^2).trans
      (Nat.pow_le_pow_left base 2)) (Nat.pow_le_pow_left a 4))
  exact le_of_eq (by ring)

include ww

theorem slope_scale : slope L A W z ≤ t^65 := by
  apply le_trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (show 4 ≤ t by omega) ww) zz) (recursion_scale base ll aa zz))
  exact le_of_eq (by ring)

theorem arity_scale : arity (slope L A W z)+1 ≤ t^68 := by
  have m : 1 ≤ t^65 := Nat.pow_pos (by omega)
  calc
    _ ≤ 26880*t^65+8+1 := Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.mul_le_mul_left _ (slope_scale base ll aa zz ww)) _) _
    _ ≤ 26889*t^65 := by omega
    _ ≤ t^3*t^65 := Nat.mul_le_mul_right _
      ((by decide : 26889 ≤ 43^3).trans (Nat.pow_le_pow_left base _))
    _ = _ := by ring

end QIso.PrimeCuts

