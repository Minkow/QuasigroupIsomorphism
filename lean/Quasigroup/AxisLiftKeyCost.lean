import Quasigroup.AxisLiftKeys
import Quasigroup.CarryPositions

/-! The list of coordinate generators fits a polynomial in the product of the visible vector counts and the number of retained axes. This includes a zero-dimensional axis in arbitrarily large characteristic. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisLift
open Carry Equiv Short Schreier
universe u v w t
variable {α : Type u} {G : Type u} [Group G] {l : List Axis.{u}}
    {d z n c : ℕ}
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 14800
set_option synthInstance.maxHeartbeats 290000
variable {ε : ℝ}
variable (a : Axis.{u})
set_option maxHeartbeats 2500000

theorem key_bound :
    (keys a).length ≤ Nat.card a.V + (Nat.card a.V)^3 := by
  rw [keys_length]
  apply Nat.add_le_add_left
  by_cases h : a.dim = 0
  · simp [h]
  have p : a.p ≤ Nat.card a.V := by
    rw [a.size]
    exact Nat.le_self_pow h _
  have q : a.dim ≤ Nat.card a.V := by
    rw [a.size]
    exact (Nat.lt_two_pow_self (n := a.dim)).le.trans (Nat.pow_le_pow_left a.prime.two_le _)
  rw [pow_succ,pow_two]
  exact Nat.mul_le_mul (Nat.mul_le_mul q q) p

theorem length_bound (l : List Axis.{u}) :
    (productKeys l).length ≤ l.length*(Carry.orders l + (Carry.orders l)^3) := by
  induction l with
  | nil => simp [productKeys]
  | cons a l ih =>
    have e : Carry.orders (a::l) = Nat.card a.V * Carry.orders l := rfl
    have m := (Nat.le_mul_of_pos_left (Carry.orders l) (Nat.card_pos (α := a.V))).trans_eq e.symm
    have j := (Nat.le_mul_of_pos_right (Nat.card a.V) (Carry.orders_pos l)).trans_eq e.symm
    rw [productKeys,List.length_append,List.length_map,List.length_map,List.length_cons,Nat.succ_mul]
    exact Nat.add_le_add (ih.trans (Nat.mul_le_mul_left _ (Nat.add_le_add m (Nat.pow_le_pow_left m _))))
      ((key_bound a).trans (Nat.add_le_add j (Nat.pow_le_pow_left j _)))

end QIso.AxisLift

