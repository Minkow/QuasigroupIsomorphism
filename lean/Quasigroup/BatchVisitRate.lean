import Quasigroup.BatchKeysCoset
import Quasigroup.NameVisitInvoice

/-! Bound the profile comparison and the initial comparison, including all lifts, by the per-proposal budget at a larger numerical coefficient. No group law is assumed at that larger coefficient. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.BatchVisit
open Carry Equiv Short Schreier Glue KnownBoard
open Factors Clifford PrimeCuts Tensor.Problem Shifts
universe u v w t
variable {G : Type u} [Group G] {α β : Type u} {l : List Axis.{u}} {n c : ℕ} {ε : ℝ}
set_option maxHeartbeats 4300000
set_option synthInstance.maxSize 18500
set_option synthInstance.maxHeartbeats 360000
open BatchFee

def rate (n c : ℕ) (ε : ℝ) := ((n:ℝ)+2)*NameBoard.budget n (BatchFee.step c) ε

abbrev Charge (n c : ℕ) (ε : ℝ) := NameVisit.Charge n (BatchFee.step c) ε
def empty : Charge n c ε := NameVisit.empty

def combined (n c : ℕ) (ε : ℝ) := 1 + KnownBoard.cost n c ε + rate n c ε

theorem positive (n c : ℕ) (ε : ℝ) : 0 ≤ combined n c ε := by
  unfold combined KnownBoard.cost rate NameBoard.budget
  positivity

variable (w : NameBoard.Ready n c ε)
include w

theorem part :
    ((2:ℝ)^KnownBoard.exponent n ε)^3 * fee n (BatchFee.step c) ε ≤
      NameBoard.budget n (BatchFee.step c) ε := by
  unfold NameBoard.budget fee
  rw [←Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),←Real.rpow_add (by norm_num : (0:ℝ)<2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  linarith [exponent_ge w.core.toWindow]

theorem high :
    NameBoard.budget n c ε ≤ NameBoard.budget n (BatchFee.step c) ε := by
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  rw [gap]
  linarith [exponent_ge w.core.toWindow]

theorem combined_le : combined n c ε ≤
    (2:ℝ)^(KnownBoard.exponent n ε)*NameBoard.budget n (BatchFee.step c) ε := by
  have u : 1 + KnownBoard.cost n c ε ≤ 2*NameBoard.budget n (BatchFee.step c) ε := by
    have d := exponent_ge w.core.toWindow
    have j : 1 ≤ NameBoard.budget n c ε := Real.one_le_rpow (by norm_num)
      (mul_nonneg (by linarith [KnownBoard.coeff_nn c]) (by linarith))
    have p : KnownBoard.cost n c ε ≤ NameBoard.budget n c ε := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      unfold KnownBoard.coefficient
      linarith
    linarith [high w]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (NameVisit.reserve w)
    (by unfold NameBoard.budget; positivity))
  unfold combined rate
  linarith

end QIso.BatchVisit

