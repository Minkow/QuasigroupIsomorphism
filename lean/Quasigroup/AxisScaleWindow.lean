import Quasigroup.AxisLetterPrepared
import Quasigroup.PrimeCutsParameters
import Quasigroup.RowBudget

/-! Use one integer interval for all retained components. The order coefficient may grow as the eighth power of the rounding parameter. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisScale
open AxisPlace AxisHold PrimeCuts
universe u v w
variable {d z B r l a m : ℕ}
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 15000
set_option synthInstance.maxHeartbeats 205000

def copies (d z : ℕ) := d/(256*z)
def degree (d z : ℕ) := 12*copies d z
def bits (z : ℕ) := 256*z
def losses (z : ℕ) := 10812*bits z

structure Window (d z B : ℕ) : Prop where
  many : 20000000 ≤ z
  floor : z^15 ≤ d
  pos : 0 < B
  order : B ≤ z^8

namespace Window
variable (w : Window d z B)
include w

theorem positive : 0 < z := by have := w.many; omega

theorem low : 1000000*B*z^2 ≤ copies d z := by
  have t : 256000000 ≤ z^4 := by
    exact (by decide : 256000000 ≤ 1000^4).trans
      (Nat.pow_le_pow_left (by have := w.many; omega) _)
  rw [copies,Nat.le_div_iff_mul_le (Nat.mul_pos (by decide) w.positive)]
  calc
    _ = 256000000*B*z^3 := by ring
    _ ≤ z^4*z^8*z^3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul t w.order)
    _ = z^15 := by ring
    _ ≤ d := w.floor

theorem wide : 100000*z ≤ copies d z := by
  have h : z ≤ z^2 := Nat.le_self_pow (by decide) _
  exact (Nat.mul_le_mul ((show 100000 ≤ 1000000 by decide).trans
    (Nat.le_mul_of_pos_right _ w.pos)) h).trans w.low

theorem large : 100000 ≤ copies d z :=
  (Nat.le_mul_of_pos_right _ w.positive).trans w.wide

omit w in
theorem upper : copies d z * (256*z) ≤ d := Nat.div_mul_le_self _ _

theorem recover : d ≤ 512*z*copies d z := by
  have h : d < (copies d z+1)*(256*z) := by
    rw [←Nat.div_lt_iff_lt_mul (Nat.mul_pos (by decide) w.positive)]
    exact Nat.lt_succ_self _
  have p : copies d z + 1 ≤ copies d z*2 := by have := w.large; omega
  exact h.le.trans ((Nat.mul_le_mul_right _ p).trans_eq (by ring))

theorem detector : 3*(2*losses z+1) ≤ Glue.RowCost.limit z := by
  unfold losses bits Glue.RowCost.limit
  nlinarith [w.many]

end Window

end QIso.AxisScale

