import Quasigroup.AxisPlanReceipt
import Quasigroup.PositionScanSquare

/-! Two different sizes enter the matrix problem. The degree of the faithful permutation action bounds a table length. Only the dimension and the prime enter the exponential bound for a tensor step. -/
noncomputable section
set_option autoImplicit false
namespace QIso.MatrixCost
open PrimeCuts Clifford PositionScan AxisPlan
variable {d z L B H c m p u : ℕ}
set_option maxHeartbeats 1280000

variable (P : Parameters c d z L B) (win : Space d z L B (scale L H))

include P win in
theorem paid_dimension :
    L*z*capacity d L H ≤ 2*units (L*d) := by
  have a := win.slots
  unfold PrimeCuts.arity at a
  have b : slope L B (scale L H) z ≤ FlagRun.size (L*d) := by omega
  have l : L ≤ scale L H := by unfold scale; omega
  have h : H ≤ scale L H := by unfold scale; omega
  have cap : capacity d L H ≤ 4*(scale L H*d) := by
    have := Nat.mul_le_mul_right d l
    have := Nat.mul_le_mul_right d h
    have := positive P
    unfold capacity
    omega
  calc
    _ ≤ L*z*(4*(scale L H*d)) := Nat.mul_le_mul_left _ cap
    _ = 4*scale L H*z*(L*d) := by ring
    _ ≤ slope L B (scale L H) z*(L*d) :=
      Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by unfold recursion; positivity))
    _ ≤ FlagRun.size (L*d)*(L*d) := Nat.mul_le_mul_right _ b
    _ ≤ _ := small_product (positive P)

structure Room (p m u : ℕ) : Prop where
  positive : 0 < u
  width : m ≤ 2*u
  points : p^m ≤ 2^(2*u)

include P win in
theorem matched (prime : p ≤ 2^(L*z)) :
    Room p (capacity d L H) (units (L*d)) := by
  have h := paid_dimension P win
  refine ⟨(positive P).trans_le (linear (positive P)),
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos P.size P.positive)).trans h,?_⟩
  apply (Nat.pow_le_pow_left prime _).trans
  rw [←pow_mul]
  exact Nat.pow_le_pow_right (by decide) h

theorem Room.tensor (r : Room p m u) : (max 1 m)^2*p^(8*m) ≤ 2^(20*u) := by
  have f := r.width
  have l := r.positive
  have t : max 1 m ≤ 2^(2*u) := (show max 1 m ≤ 2*u by omega).trans (Nat.lt_two_pow_self.le)
  rw [Nat.mul_comm 8 m,pow_mul]
  apply (Nat.mul_le_mul (Nat.pow_le_pow_left t 2) (Nat.pow_le_pow_left r.points 8)).trans_eq
  rw [←pow_mul,←pow_mul,←pow_add]
  congr 1
  omega

end QIso.MatrixCost

