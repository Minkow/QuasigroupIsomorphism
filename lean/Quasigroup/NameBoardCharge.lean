import Quasigroup.NameBoardFamily
import Quasigroup.KnownBoardInvoice

/-! Combine the number of record calls and the charges of the actual inner comparisons at the original logarithm. Include a unit for each search node and each attempted branch. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.NameBoard
open Equiv Short Schreier Glue Carry KnownBoard Clifford PrimeCuts Tensor.Problem Shifts
universe u v w t
variable {G : Type u} [Group G] {n c : ℕ} {ε : ℝ}
set_option maxHeartbeats 4600000
set_option synthInstance.maxSize 17500
set_option synthInstance.maxHeartbeats 350000

def budget (n c : ℕ) (ε : ℝ) := (2:ℝ)^((ShearBill.coefficient 2 c + 17)*exponent n ε)

theorem power (w : Ready n c ε) :
    (calls n ε : ℝ) ≤ (2:ℝ)^(16*exponent n ε) := by
  have e : ε ≤ 1/7 := w.small.le.trans ((narrow 1).trans (by norm_num [τ]))
  have a := index_exponent w.core.big w.core.positive e 1
  have b : costLog n*costLog n/tableZ n ε ≤ 2*1*costLog n^2/tableZ n ε :=
    Nat.div_le_div_right (by rw [pow_two]; omega)
  rw [calls,Nat.cast_pow,Nat.cast_ofNat,← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  exact (Nat.cast_le.mpr b).trans (by simpa only [Nat.cast_one,mul_one] using a)

namespace Ledger
variable {G : Type u} (u : Ledger G n c ε)
def total := u.run.nodes + u.run.comparisons + u.weight

theorem fits (w : Ready n c ε) (size : u.run.nodes + u.run.comparisons ≤ calls n ε) :
    (u.total : ℝ) ≤ budget n c ε := by
  have d := exponent_ge w.core.toWindow
  have q : 1 ≤ fee n c ε := Real.one_le_rpow (by norm_num)
    (mul_nonneg (coeff_nn _) (by linarith))
  have p := (Nat.cast_le (α := ℝ) |>.mpr size).trans (power w)
  rw [total,Nat.cast_add]
  calc
    _ ≤ (2:ℝ)^(16*exponent n ε) + (2:ℝ)^(16*exponent n ε) * fee n c ε :=
      add_le_add p (u.paid.trans (mul_le_mul_of_nonneg_right p (by linarith)))
    _ ≤ 2 * ((2:ℝ)^(16*exponent n ε) * fee n c ε) := by
      nlinarith [show 0 ≤ (2:ℝ)^(16*exponent n ε) by positivity]
    _ = (2:ℝ)^(1 + (16*exponent n ε + ShearBill.coefficient 2 c * exponent n ε)) := by
      rw [fee,Real.rpow_add (by norm_num),Real.rpow_one,Real.rpow_add (by norm_num)]
    _ ≤ budget n c ε := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      linarith
end Ledger

end QIso.NameBoard

