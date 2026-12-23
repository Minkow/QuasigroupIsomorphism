import Quasigroup.BatchMemoBill
import Quasigroup.BatchFeeLedger
import Quasigroup.NameVisitInvoice

/-! The comparison table and the active search together fit the original allowance. No change of exponent is needed. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.BatchMemo
open Equiv Short Schreier Glue Records
universe u v w t
variable {G : Type u} [Group G] {X Y T : Type u}
open KnownBoard Clifford PrimeCuts NameBoard
variable {n c k : ℕ} {ε : ℝ}
set_option maxHeartbeats 4100000
set_option synthInstance.maxSize 17600
set_option synthInstance.maxHeartbeats 360000
open BatchBook

variable (w : NameBoard.Ready n c ε)
include w

theorem extra : (2*(n:ℝ))^2 ≤ (2:ℝ)^(16*KnownBoard.exponent n ε) := by
  have h := NameVisit.reserve w
  have p : 2*(n:ℝ) ≤ ((2:ℝ)^KnownBoard.exponent n ε)^2 :=
    by nlinarith [sq_nonneg ((2:ℝ)^KnownBoard.exponent n ε - 1)]
  refine (pow_le_pow_left₀ (by positivity) p 2).trans ?_
  rw [←pow_mul,←Real.rpow_mul_natCast (by norm_num)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  norm_num
  linarith [exponent_ge w.core.toWindow]

omit [Group G] in
theorem combined (u : NameBoard.Ledger G n (BatchFee.step c) ε)
    (small : u.run.nodes + u.run.comparisons ≤ NameBoard.calls n ε) {b : ℕ}
    (first : (b:ℝ) ≤ (2*(n:ℝ))^2 * fee n (BatchFee.step c) ε) :
    ((b+u.total:ℕ):ℝ) ≤ NameBoard.budget n (BatchFee.step c) ε := by
  let A := (2:ℝ)^(16*KnownBoard.exponent n ε)
  let F := fee n (BatchFee.step c) ε
  have d := exponent_ge w.core.toWindow
  have t : 1 ≤ F := Real.one_le_rpow (by norm_num)
    (mul_nonneg (KnownBoard.coeff_nn _) (by linarith))
  have p := (Nat.cast_le (α := ℝ) |>.mpr small).trans (NameBoard.power w)
  have az : 0 ≤ A := by unfold A; positivity
  have fz : 0 ≤ F := by linarith
  have t₁ : (b:ℝ) ≤ A*F := first.trans (mul_le_mul_of_nonneg_right (extra w) fz)
  have t₂ : (u.total:ℝ) ≤ A+A*F := by
    rw [NameBoard.Ledger.total,Nat.cast_add]
    exact add_le_add p (u.paid.trans (mul_le_mul_of_nonneg_right p fz))
  have t₃ : (3:ℝ) ≤ 2^KnownBoard.exponent n ε := by linarith [NameVisit.reserve w, Nat.cast_nonneg (α := ℝ) n]
  rw [Nat.cast_add]
  calc
    _ ≤ 3 * (A*F) := by nlinarith
    _ ≤ (2:ℝ)^KnownBoard.exponent n ε * (A*F) :=
      mul_le_mul_of_nonneg_right t₃ (mul_nonneg az fz)
    _ = NameBoard.budget n (BatchFee.step c) ε := by
      unfold A F fee NameBoard.budget
      rw [←Real.rpow_add (by norm_num),←Real.rpow_add (by norm_num)]
      congr 1
      ring

end QIso.BatchMemo

