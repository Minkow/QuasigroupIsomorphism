import Quasigroup.NameBoardCharge
import Quasigroup.AxisLiftReserve

/-! One additional term per proposal absorbs an entire preliminary name comparison. The old fee and the position-orbit fee remain distinct. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.NameVisit
open Equiv Finset Follow Agenda Geometry Carry KnownBoard PrimeCuts
universe u v w t
variable {α : Type u} [Fintype α] {P Q : Table α} {H : Stage P} {K : Stage Q}
  {C D : Config P} {s : Stack.Scale} {n z k c : ℕ} {p : Page H} {L : List (Page H)}
  {l : List Axis.{u}} {ε : ℝ}
set_option maxHeartbeats 6700000
set_option synthInstance.maxSize 22000
set_option synthInstance.maxHeartbeats 510000

def rate (n c : ℕ) (ε : ℝ) := ((n:ℝ)+2)*NameBoard.budget n c ε

structure Charge (n c : ℕ) (ε : ℝ) where
  amount : ℕ
  paid : (amount:ℝ) ≤ rate n c ε

def empty : Charge n c ε := ⟨0,by rw [Nat.cast_zero]; unfold rate NameBoard.budget; positivity⟩

def combined (n c : ℕ) (ε : ℝ) := 1 + KnownBoard.cost n c ε + rate n c ε

theorem positive (n c : ℕ) (ε : ℝ) : 0 ≤ combined n c ε := by
  unfold combined KnownBoard.cost rate NameBoard.budget
  positivity

variable (w : NameBoard.Ready n c ε)
include w
theorem reserve : (n:ℝ)+4 ≤ (2:ℝ)^KnownBoard.exponent n ε := by
  have p := w.core.big
  have m : n+4 ≤ 2^(2+Clifford.costLog n) := by
    rw [pow_add]
    have := KnownBoard.binary p
    omega
  refine le_trans (by exact_mod_cast m : (n:ℝ)+4 ≤ (2:ℝ)^(2+Clifford.costLog n:ℕ)) ?_
  rw [← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  linarith [cost_upper (show 0 < n by omega),
    Entropy.Window.lg_ge p,AxisLift.growth w.core]

theorem combined_le : combined n c ε ≤
    (2:ℝ)^(KnownBoard.exponent n ε)*NameBoard.budget n c ε := by
  have d := exponent_ge w.core.toWindow
  have b : 1 ≤ NameBoard.budget n c ε := Real.one_le_rpow (by norm_num)
    (mul_nonneg (by linarith [KnownBoard.coeff_nn c]) (by linarith))
  have f : KnownBoard.cost n c ε ≤ NameBoard.budget n c ε := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    unfold KnownBoard.coefficient
    linarith
  apply le_trans _ (mul_le_mul_of_nonneg_right (reserve w) (by linarith))
  unfold combined rate
  linarith

end QIso.NameVisit

