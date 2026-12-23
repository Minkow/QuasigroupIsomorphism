import Quasigroup.FibreScaleExponent

/-! The factor of two in the generic index estimate allows half its exponent for this particular use. Taking floors before doubling can only reduce the left side. -/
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

def base (n : ℕ) (ε : ℝ) := (2:ℝ)^KnownBoard.exponent n ε

theorem two : 2 ≤ base n ε := by
  unfold base
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
    (by norm_num : (1:ℝ) ≤ 2) (exponent_ge w.core.toWindow)

theorem calls : (NameBoard.calls n ε:ℝ) ≤ base n ε ^ 8 := by
  have e : ε ≤ 1/7 := w.small.le.trans ((narrow 1).trans (by norm_num [τ]))
  have a := index_exponent w.core.big w.core.positive e 1
  let d := costLog n
  let z := tableZ n ε
  have v : 2*(d*d/z) ≤ 2*1*d^2/z := by
    have p : 0 < z := positive w.toReady
    rw [Nat.le_div_iff_mul_le p,mul_assoc,show 2*1*d^2 = 2*(d*d) by ring]
    exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
  rw [NameBoard.calls,Nat.cast_pow,Nat.cast_ofNat,←Real.rpow_natCast,base,
    ←Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have q := (Nat.cast_le (α := ℝ) |>.mpr v).trans a
  rw [Nat.cast_one,mul_one,Nat.cast_mul,Nat.cast_ofNat] at q
  rw [KnownBoard.exponent,Nat.cast_ofNat]
  unfold d z at q
  linarith

end QIso.FibreScale

