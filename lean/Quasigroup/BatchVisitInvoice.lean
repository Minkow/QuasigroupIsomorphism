import Quasigroup.BatchVisitRate

/-! The retained base generators are charged separately from the identity table. The same inequality covers a failed plan, a failed row comparison and a nonempty coset. -/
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

variable (w : NameBoard.Ready n c ε)
include w

theorem invoice :
    NameVisit.rate n c ε + (BatchKeys.price n c ε +
      NameBoard.budget n (BatchFee.step c) ε) ≤ rate n c ε := by
  let R := (2:ℝ)^KnownBoard.exponent n ε
  let B := NameBoard.budget n (BatchFee.step c) ε
  let F := fee n (BatchFee.step c) ε
  let L := ((6*costLog n^2:ℕ):ℝ)
  have x : (n:ℝ) + 4 ≤ R := NameVisit.reserve w
  have y : L + 1 ≤ R := AxisLift.reserve_plus w.core
  have u : (3*n+2+L*n:ℝ) ≤ R^3 := by
    have j : L + 3 ≤ R^2 := by nlinarith
    have i := mul_le_mul x j (by unfold L; positivity) (by linarith)
    nlinarith [show 0 ≤ L by unfold L; positivity]
  have k : (3*n+2+L*n:ℝ)*F ≤ B :=
    (mul_le_mul_of_nonneg_right u (by unfold F fee; positivity)).trans (part w)
  have t : NameVisit.rate n c ε ≤ (n+2:ℝ)*F :=
    mul_le_mul_of_nonneg_left (BatchFee.high w) (by positivity)
  have b : 0 ≤ B := by unfold B NameBoard.budget; positivity
  have a : 2 ≤ (n:ℝ) := by exact_mod_cast w.core.big
  change NameVisit.rate n c ε + (B + n*F + (B + L*(n*F) + n*F) + B) ≤ (n+2:ℝ)*B
  nlinarith [mul_le_mul_of_nonneg_right a b]

theorem none_paid : NameVisit.rate n c ε ≤ rate n c ε :=
  mul_le_mul_of_nonneg_left (high w) (by positivity)

end QIso.BatchVisit

