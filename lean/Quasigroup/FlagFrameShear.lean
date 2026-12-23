import Quasigroup.FlagFrameLift

/-! A pair of fixed neighbors has one residual additive map. Each map has an explicit lift supported on their common interval, with inverse obtained by negation. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FlagFrame
open Carry Wiring Geometry Entropy.Window
universe u v w z
variable {B : Axis.{u}} {m n d : ℕ} {τ : ℝ}
variable {g f : AddAut B.V} {L U : Flat B} {x : B.V}
namespace Slice
variable {D : Slice B}
variable {E : Slice B} (h : D.hi = E.lo) (a : E.axis.V →+ D.axis.V)

def cross {B : Axis.{u}} (D E : Slice B) (g : AddAut B.V) : E.axis.V →+ D.axis.V :=
  D.read.comp ((g.toAddMonoidHom - AddMonoidHom.id _).comp E.write)

theorem cross_apply (y : E.axis.V) : cross D E g y = D.read (g (E.write y)-E.write y) := rfl

def shift (D E : Slice B) (a : E.axis.V →+ D.axis.V) : B.V →+ B.V :=
  AddMonoidHom.id _ + D.write.comp (a.comp E.read)

theorem shifts (x : B.V) : shift D E a x = x+D.write (a (E.read x)) := rfl

include h

theorem quiet_on_lower (m : x ∈ D.hi) : shift D E a x = x := by
  rw [shifts,E.vanishes (h ▸ m),map_zero,map_zero,add_zero]

theorem shear_move (x : B.V) : shift D E a x - x ∈ E.lo := by
  rw [shifts,add_sub_cancel_left,← h]
  exact D.write_in _

theorem shear_undo (x : B.V) : shift D E (-a) (shift D E a x) = x := by
  have w := E.vanishes (shear_move h a x)
  rw [map_sub,sub_eq_zero] at w
  rw [shifts (-a),w,shifts,AddMonoidHom.neg_apply,map_neg,add_neg_cancel_right]

def shear (h : D.hi = E.lo) (a : E.axis.V →+ D.axis.V) : AddAut B.V where
  toFun := shift D E a
  invFun := shift D E (-a)
  left_inv := shear_undo h a
  right_inv := by simpa only [neg_neg] using shear_undo h (-a)
  map_add' := map_add _

theorem shear_left : D.Quiet (shear h a) := by
  intro x m
  change shift D E a x - x ∈ D.lo
  rw [quiet_on_lower h a m,sub_self]
  exact D.lo.zero_mem

theorem shear_right : E.Quiet (shear h a) := fun x _ => shear_move h a x

theorem shear_cross : cross D E (shear h a) = a := by
  apply AddMonoidHom.ext
  intro y
  change D.read (shift D E a (E.write y)-E.write y) = a y
  rw [shifts,add_sub_cancel_left,read_write,read_write]

end Slice

end QIso.FlagFrame

