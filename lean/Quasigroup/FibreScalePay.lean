import Quasigroup.FibreScaleSmall
import Quasigroup.FibreMeterBound

/-! One projection uses at most R setup comparisons and R to the eighth power search units. A single service fee covers either type of request. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreScale
open Short Schreier Glue Factors KnownBoard Clifford PrimeCuts FibreLink
universe u
variable {n c k : ℕ} {ε : ℝ}
set_option maxHeartbeats 3600000
set_option synthInstance.maxSize 19000
set_option synthInstance.maxHeartbeats 360000
variable (w : Ready n c ε)
include w

omit w in
theorem arithmetic {R F a b : ℝ} (s : 2 ≤ R) (t : 1 ≤ F)
    (u : a ≤ R) (v : b ≤ R^8) :
    (a+b)*(1+F) ≤ R^10*F := by
  have h : R ≤ R^8 := le_self_pow₀ (by linarith) (by decide)
  have x : a+b ≤ R^9 := by
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left s (by positivity : 0 ≤ R^8)]
  have y : 1+F ≤ R*F := by nlinarith
  exact (mul_le_mul x y (by linarith) (by positivity)).trans_eq (by ring)

theorem one (j : ℕ) : 1 ≤ KnownBoard.fee n j ε :=
  Real.one_le_rpow (by norm_num) (mul_nonneg (KnownBoard.coeff_nn _)
    (by linarith [exponent_ge w.core.toWindow]))

theorem each (k : ℕ) (r : FibreMeter.Rate) (f : 1 ≤ r.fee) :
    FibreMeter.price (profile w.toReady k) r ≤ base n ε ^ 10 * r.fee := by
  rw [FibreMeter.price,Nat.cast_add]
  exact arithmetic (two w) f (setup w) (calls w)

end QIso.FibreScale

