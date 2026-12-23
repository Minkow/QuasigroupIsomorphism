import Quasigroup.AxisScaleWindow

/-! An integer gap for the cross-characteristic estimate. The comparison uses a fraction of the retained rank and no fixed-parameter asymptotic notation. -/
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

theorem exponential {x : ℕ} (large : 20 ≤ x) : 100*(x+1) ≤ 2^x := by
  induction x,large using Nat.le_induction with
  | base => decide
  | succ x _ ih => rw [pow_succ]; omega

theorem gap (big : 100000 ≤ r) (le : a ≤ r^3) : a^8 < 2^(6*r-2) := by
  have h : r ≤ 2^(r/100) := (show r ≤ 100*(r/100+1) by omega).trans (exponential (by omega))
  refine (Nat.pow_le_pow_left (le.trans (Nat.pow_le_pow_left h _)) 8).trans_lt ?_
  rw [←pow_mul,←pow_mul]
  exact Nat.pow_lt_pow_right (by decide) (by omega)

namespace Window
variable (w : Window d z B)
include w

theorem cube : 2*(B*d^2) < copies d z ^ 3 := by
  let r := copies d z
  have rp : 0 < r := (by decide : 0 < 100000).trans_le w.large
  have pos : 0 < B*z^2 := Nat.mul_pos w.pos (Nat.pow_pos w.positive)
  have ll : 524288*B*z^2 < r := lt_of_lt_of_le (by nlinarith) w.low
  calc
    2*(B*d^2) ≤ 2*(B*(512*z*r)^2) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left w.recover _))
    _ = 524288*B*z^2*r^2 := by ring
    _ < r*r^2 := Nat.mul_lt_mul_of_pos_right ll (Nat.pow_pos rp)
    _ = copies d z ^ 3 := by unfold r; ring

theorem room : Room d (B*d^2) (copies d z) := by
  have u : d ≤ B*d^2 := (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans
    (Nat.le_mul_of_pos_left _ w.pos)
  exact ⟨(by have := w.large; omega),(Nat.mul_le_mul_left _ u).trans_lt w.cube,
    w.cube.trans_le (Nat.pow_le_pow_left (by omega) _),
    gap w.large ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans w.cube.le)⟩

end Window

end QIso.AxisScale

