import Quasigroup.NormalGateWidth

/-! The matrix base has at most four times the binary input length. Adding the point base leaves both the domain size and the combined base length within the same capacity. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.NormalGate
open Carry Wiring Equiv Short Schreier
universe u v w t
variable {α : Type u} {G : Type u} [Group G] {l : List Axis.{u}}
    {d z n c : ℕ}
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 14800
set_option synthInstance.maxHeartbeats 290000
open Factors Clifford PrimeCuts Tensor.Problem Shifts
variable {ε : ℝ}
open KnownBoard
set_option maxHeartbeats 2500000
variable (w : Room n c ε)

variable (room : Carry.volume l ≤ 2 * Real.logb 2 n)
include w room

theorem rows :
    Nat.card (Tuple (axes l)) ≤ width n ε := by
  rw [KnownBoard.volume]
  exact (tuples w.big room).trans
    ((Nat.pow_le_pow_right (by decide : 0 < 2)
      (show 2*costLog n ≤ 6*costLog n by omega)).trans (capacity w))

theorem first :
    (MatrixMeet.first (axes l)).length ≤ width n ε := by
  have t := (KnownBoard.volume l).le.trans (tuples w.big room)
  exact (MatrixMeet.first_short _ t).trans
    (by have := (Nat.lt_two_pow_self (n := 6*costLog n)).le.trans (capacity w); omega)

theorem combined (V : List α) (len : V.length ≤ n) :
    (base l V).length ≤ width n ε := by
  refine (KnownBoard.short V (tuples w.big room)).trans (le_trans ?_ (capacity w))
  have a := len.trans (binary w.big)
  have b := Nat.lt_two_pow_self (n := costLog n)
  have t : 1 ≤ costLog n := by unfold costLog; omega
  refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 3+costLog n ≤ 6*costLog n by omega))
  rw [pow_add]
  omega

end QIso.NormalGate

