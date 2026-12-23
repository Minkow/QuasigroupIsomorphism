import Quasigroup.MiddleUnits

/-! Two powers of W separate the return loss and the energy test. The return exponent uses t itself and the same K is both the cutoff and the multiplicity bound. -/
set_option autoImplicit false
namespace QIso.Middle
open Finset
universe u v w i t
variable {W g a b j k s d l m p r : ℕ}
namespace Width
variable (h : Width W g)
include h

omit h in
theorem word (u : s ≤ W) : g*s ≤ level W g 1 :=
  (Nat.mul_le_mul_left _ u).trans_eq ((mul_comm g W).trans (depth _ _))

theorem freq_loss (u : s ≤ W) :
    2+s+g*s+(g+1)*(2*s) ≤ level W g 2 := by
  have t := word (g := g) u
  have r := u.trans h.Wle
  have q := h.pos 1
  have a := h.capacity (by decide : 1 < 2) (by decide : 8 ≤ 1048576)
  rw [show (g+1)*(2*s) = 2*(g*s)+2*s by ring]
  omega

theorem energy_loss (u : s ≤ W) :
    2+2*(g*s)+(g+1)*(2*s)+level W g 2 < level W g 4 := by
  have t := h.freq_loss u
  have r := h.capacity (by decide : 2 < 4) (by decide : 4 ≤ 1048576)
  have v := h.pos 2
  omega

theorem lower (u : s ≤ W) : 1+g*s ≤ level W g 15 := by
  have t := word (g := g) u
  have y := h.gt (by decide : 1 < 15)
  omega

theorem high : 1+g+level W g 2 ≤ level W g 15 := by
  have t := h.up 2
  have v := h.positive
  have y := h.capacity (by decide : 2 < 15) (by decide : 3 ≤ 1048576)
  omega

theorem translation (u : s ≤ W) :
    level W g 6+1+g*s ≤ shifts W g := by
  unfold shifts
  have v := h.gt (by decide : 1 < 6)
  have t := word (g := g) u
  omega

theorem per_cell : 2*shifts W g + g ≤ level W g 15 := by
  have v := h.capacity (by decide : 6 < 15) (by decide : 5 ≤ 1048576)
  have t := h.up 6
  unfold shifts
  omega

end Width

end QIso.Middle

