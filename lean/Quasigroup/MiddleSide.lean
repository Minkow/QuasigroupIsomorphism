import Quasigroup.MiddleUnits

/-! The whole number of grid entries fits the image bound. At least half the naming allowance is reserved for the row and column images. -/
set_option autoImplicit false
namespace QIso.Middle
open Finset
universe u v w i t
variable {W g a b j k s d l m p r : ℕ}
namespace Width
variable (h : Width W g)
include h

omit h in
theorem top (W g : ℕ) : (side W g)^2 ≤ level W g 9 := Nat.sqrt_le' _

theorem bottom : level W g 8 ≤ (side W g)^2 := by
  have v := h.capacity (by decide : 8 < 9) (by decide : 3 ≤ 1048576)
  have y := Nat.sqrt_le_add (level W g 9)
  have j := Nat.le_mul_self (side W g)
  unfold side at *
  rw [sq]
  omega

theorem side_pos : 1 ≤ side W g :=
  Nat.sqrt_pos.mpr (h.pos _)

theorem wide : 4*W ≤ side W g := by
  apply Nat.le_sqrt'.mpr
  have y : W^2 ≤ level W g 2 := Nat.le_mul_of_pos_right _ h.positive
  rw [mul_pow]
  exact (Nat.mul_le_mul_left _ y).trans
    (h.capacity (by decide : 2 < 9) (by decide))

theorem names (u : l ≤ g) :
    W*(l+2*shifts W g+2*side W g) ≤ (side W g)^2 := by
  have a : l+2*shifts W g ≤ 5*level W g 6 := by
    have y := u.trans (h.up 6)
    unfold shifts
    omega
  have c := Nat.mul_le_mul_left W a
  rw [mul_left_comm W 5,times,show 6+1=7 by rfl] at c
  have v := (h.capacity (by decide : 7 < 8) (by decide : 10 ≤ 1048576)).trans h.bottom
  have y := Nat.mul_le_mul_right (side W g) h.wide
  rw [mul_assoc,← sq] at y
  rw [Nat.mul_add W _ (2*side W g),mul_left_comm W 2]
  omega

end Width

end QIso.Middle

