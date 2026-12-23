import Quasigroup.AxisScaleBoard
import Quasigroup.FibreScaleCalls

/-! A uniform integer envelope for the second cut. Its exponent dominates one mixed-call bound together with its matrix budget. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisReturn
open Clifford PrimeCuts AxisScale
universe u
variable {d z n c k : ℕ} {ε : ℝ}
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 18200
set_option synthInstance.maxHeartbeats 307000

variable (w : FibreScale.Ready n c ε)
include w

def fuel (n : ℕ) (ε : ℝ) := 2^(2*2*costLog n^2/tableZ n ε)

theorem above : height n ε ≤ AxisScale.span n ε :=
  Nat.le_mul_of_pos_left _ (window w).positive

theorem combined :
    2^(112*AxisScale.span n ε)*unitCost n ε ≤ fuel n ε := by
  rw [unitCost,←pow_add,fuel]
  apply Nat.pow_le_pow_right (by decide)
  have f := (window w).floor
  have q : 1072 ≤ tableZ n ε := (by decide : 1072 ≤ 20000000).trans (window w).many
  rw [Nat.le_div_iff_mul_le (window w).positive]
  let z := tableZ n ε
  let d := costLog n
  calc
    _ = 1072*z^9*d := by unfold AxisScale.span AxisScale.height z d; ring
    _ ≤ z*z^9*d := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ q)
    _ = z^10*d := by ring
    _ ≤ d*d := Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right (window w).positive
      (by decide : 10 ≤ 15)).trans f)
    _ ≤ 2*2*costLog n^2 := by unfold d; nlinarith

theorem width : 2^height n ε ≤ fuel n ε :=
  (Nat.pow_le_pow_right (by decide) ((above w).trans
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 112)))).trans
    ((Nat.le_mul_of_pos_right _ (by unfold unitCost; positivity)).trans (combined w))

theorem mass : tableZ n ε^8*costLog n^2 ≤ fuel n ε := by
  have e := (Nat.le_self_pow (by decide : 15 ≠ 0) _).trans (window w).floor
  have p := (window w).positive
  have t : 10 ≤ 8*tableZ n ε^7 := by
    have := Nat.le_self_pow (by decide : 7 ≠ 0) (tableZ n ε)
    have := (window w).many
    omega
  calc
    _ ≤ costLog n ^ 10 := (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left e 8)).trans_eq (by ring)
    _ ≤ (2^costLog n)^10 := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ ≤ 2^height n ε := by
      rw [←pow_mul,Nat.mul_comm]
      exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ t)
    _ ≤ _ := width w

theorem two : 2 ≤ fuel n ε :=
  (show 2 ≤ 2^height n ε by simpa using
    (Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ height n ε from high w))).trans (width w)

end QIso.AxisReturn

