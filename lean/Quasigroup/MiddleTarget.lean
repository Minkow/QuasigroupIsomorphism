import Quasigroup.MiddleSide
import Quasigroup.MiddleGaps

/-! The grid-energy inequality retains a strict gap after paying for the halved density, all recorded multiplicities and the binary subset sums. -/
set_option autoImplicit false
namespace QIso.Middle
open Finset
universe u v w i t
variable {W g a b j k s d l m p r : ℕ}
namespace Width
variable (h : Width W g)
include h

theorem graph_gap (v : s ≤ W) :
    (1+g*s+2*shifts W g)*3 + (W+1)*(4*(side W g)^2) < level W g 11 := by
  have t := h.translation v
  have a := (Nat.mul_le_mul_left W (top W g)).trans (h.cost (by decide : 9 < 10))
  have y := (top W g).trans (h.monotone (by decide : 9 ≤ 10))
  have z := h.monotone (by decide : 6 ≤ 10)
  have p := h.pos 10
  have e := h.capacity (by decide : 10 < 11) (by decide : 32 ≤ 1048576)
  rw [show (W+1)*(4*(side W g)^2) = 4*(W*(side W g)^2)+4*(side W g)^2 by ring]
  unfold shifts at *
  omega

theorem margin :
    20*level W g 6 < level W g 15 := by
  have t := h.capacity (by decide : 6 < 15) (by decide : 21 ≤ 1048576)
  have e := h.pos 6
  omega

theorem pfr_small :
    2*(65536*W*level W g 4) ≤ level W g 6 := by
  rw [mul_assoc 65536,times,← mul_assoc]
  exact h.capacity (by decide) (by decide)

theorem pfr_large :
    40*(65536*W*level W g 11) ≤ level W g 15 := by
  have a := h.capacity (by decide : 12 < 13) (by decide : 65536 ≤ 1048576)
  have t := h.capacity (by decide : 13 < 15) (by decide : 40 ≤ 1048576)
  rw [mul_assoc 65536,times]
  exact (Nat.mul_le_mul_left _ a).trans t

end Width

end QIso.Middle

