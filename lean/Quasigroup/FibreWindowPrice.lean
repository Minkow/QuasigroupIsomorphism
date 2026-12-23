import Quasigroup.FibreWindowScale

/-! The setup table has one entry per ordered pair of roots. The large-parameter condition alone bounds even this full square by the search budget. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreWindow
open Glue Glue.Active Gluing FibreScale KnownBoard Clifford PrimeCuts
universe u
variable {n c k : ℕ} {ε : ℝ}
set_option maxHeartbeats 2900000
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 320000
variable (w : FibreScale.Ready n c ε) (top : k ≤ tableZ n ε ^ 6)
include w

open FibreLink FibreMeter

omit w in
theorem setup_le (l : Limits) : (2^(l.rows*l.d))^2 ≤ l.calls := by
  rw [Limits.calls,←pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  rw [Nat.le_div_iff_mul_le l.pos]
  calc
    _ = 2*l.rows*l.z*l.d := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right l.z
      (Nat.mul_le_mul_left 2 (Nat.le_succ _))).trans l.large)

theorem price_le (k : ℕ) :
    price (profile w k) (inner n c ε) ≤ base n ε ^ 10 * KnownBoard.fee n c ε := by
  let l := profile w k
  have h := two w
  have p : (l.calls:ℝ) ≤ base n ε ^ 8 := calls w
  have x : (((2^(l.rows*l.d))^2 + l.calls:ℕ):ℝ) ≤ base n ε ^ 9 := by
    rw [Nat.cast_add,pow_succ (FibreScale.base n ε) 8]
    have f := (Nat.cast_le (α := ℝ) |>.mpr (setup_le l)).trans p
    nlinarith [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ base n ε ^ 8)]
  have y : 1 + KnownBoard.fee n c ε ≤ base n ε * KnownBoard.fee n c ε := by
    nlinarith [one w c]
  exact (mul_le_mul x y (by linarith [one w c]) (by positivity)).trans_eq (by ring)

theorem price_next (k : ℕ) :
    price (profile w k) (inner n c ε) ≤ KnownBoard.fee n (BatchFee.step c) ε := by
  refine (price_le w k).trans ?_
  unfold FibreScale.base KnownBoard.fee
  rw [←Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),←Real.rpow_add (by norm_num),
    BatchFee.gap]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  linarith [exponent_ge w.core.toWindow]

end QIso.FibreWindow

