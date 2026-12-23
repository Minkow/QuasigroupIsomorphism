import Quasigroup.NameBoardApply
import Quasigroup.KnownBoardTransport

/-! The visible action may use both the old root points and all vectors of the new axis. Its degree and its base length are controlled independently of the order of the acting group. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.WideBoard
open Carry Wiring Equiv Short Schreier Glue KnownBoard
open Factors Clifford PrimeCuts Tensor.Problem Shifts
universe u v w t
variable {G : Type u} [Group G] {α β : Type u} {l : List Axis.{u}} {n c : ℕ} {ε : ℝ}
set_option maxHeartbeats 4300000
set_option synthInstance.maxSize 18500
set_option synthInstance.maxHeartbeats 360000

variable (big : 2 ≤ n)
include big

theorem visible : n + n^2 ≤ 2^(3*costLog n) := by
  have h := binary big
  have t : n^2 ≤ 2^(2*costLog n) := by
    rw [Nat.mul_comm,pow_mul]
    exact Nat.pow_le_pow_left h _
  refine (Nat.add_le_add (le_trans (show n ≤ n^2 by nlinarith) t) t).trans ?_
  rw [←two_mul,←pow_succ']
  exact Nat.pow_le_pow_right (by decide) (by unfold costLog; omega)

omit big in
theorem twice : 2^(3*costLog n) + 2^(3*costLog n) ≤ 2^(6*costLog n) := by
  rw [←two_mul,←pow_succ']
  exact Nat.pow_le_pow_right (by decide) (by unfold costLog; omega)

variable (room : Carry.volume l ≤ 2*Real.logb 2 n)
include room

theorem domain [Finite α] (count : Nat.card α ≤ n+n^2) :
    Nat.card (Domain α l) ≤ 2^(6*costLog n) := by
  rw [Domain,Nat.card_sum,KnownBoard.volume]
  exact (Nat.add_le_add (count.trans (visible big)) ((tuples big room).trans
    (Nat.pow_le_pow_right (by decide) (by omega)))).trans twice

theorem base_length (V : List α) (len : V.length ≤ n+n^2) :
    (KnownBoard.base l V).length ≤ 2^(6*costLog n) := by
  refine (KnownBoard.short V (tuples big room)).trans
    ((Nat.add_le_add (len.trans (visible big)) ?_).trans twice)
  have t : 1 ≤ costLog n := by unfold costLog; omega
  have a := Nat.lt_two_pow_self (n := costLog n)
  have p : 2^(2+costLog n) ≤ 2^(3*costLog n) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_add] at p
  omega

omit room big in
theorem wide : 2^(6*costLog n) ≤ NameBoard.limit n ε :=
  Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))

end QIso.WideBoard

