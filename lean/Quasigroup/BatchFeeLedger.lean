import Quasigroup.BatchFeeRate

/-! Use the original order and exponent for the entire record search. The numerical ceiling of each bill may use the larger coefficient without changing any input hypothesis. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.BatchFee
open Equiv Short Schreier Glue Carry KnownBoard Clifford PrimeCuts NameBoard Sweep
universe u v w t
variable {G : Type u} [Group G] {D α β : Type u} {P : Table α} {V : Family P}
  {n c k : ℕ} {ε : ℝ} {s : State G}
set_option maxHeartbeats 4100000
set_option synthInstance.maxSize 17600
set_option synthInstance.maxHeartbeats 360000

variable (w : NameBoard.Ready n c ε)
include w

omit [Group G] in
theorem charge (u : NameBoard.Ledger G n (step c) ε)
    (small : u.run.nodes + u.run.comparisons ≤ NameBoard.calls n ε) :
    (u.total:ℝ) ≤ NameBoard.budget n (step c) ε := by
  have d := exponent_ge w.core.toWindow
  have t : 1 ≤ fee n (step c) ε := Real.one_le_rpow (by norm_num)
    (mul_nonneg (KnownBoard.coeff_nn _) (by linarith))
  have p := (Nat.cast_le (α := ℝ) |>.mpr small).trans (NameBoard.power w)
  rw [NameBoard.Ledger.total,Nat.cast_add]
  calc
    _ ≤ (2:ℝ)^(16*KnownBoard.exponent n ε) +
        (2:ℝ)^(16*KnownBoard.exponent n ε)*fee n (step c) ε :=
      add_le_add p (u.paid.trans (mul_le_mul_of_nonneg_right p (by linarith)))
    _ ≤ 2 * ((2:ℝ)^(16*KnownBoard.exponent n ε)*fee n (step c) ε) := by
      nlinarith [show 0 ≤ (2:ℝ)^(16*KnownBoard.exponent n ε) by positivity]
    _ = (2:ℝ)^(1+(16*KnownBoard.exponent n ε +
        ShearBill.coefficient 2 (step c) * KnownBoard.exponent n ε)) := by
      rw [fee,Real.rpow_add (by norm_num),Real.rpow_one,Real.rpow_add (by norm_num)]
    _ ≤ NameBoard.budget n (step c) ε := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      linarith

omit w in
theorem size :
    (2:ℕ)^((2+cut n ε)*costLog n) ≤ limit n ε :=
  Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by unfold width; omega))
end QIso.BatchFee

