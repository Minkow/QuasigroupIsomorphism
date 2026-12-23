import Quasigroup.WittModel

/-! In a marked form the value on a displacement of an isometry is read from the pairing alone. This uses no division by two. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Polar
open Module Parabolic Sesqui
universe v
variable {K X : Type v} [Field K] [AddCommGroup X] [Module K X]

namespace Model
variable (O : Model K X)

variable (t : O.marked = true)
include t

theorem origin : O.q 0 = 0 := by
  have k := (O.extra t).2.1 0 0
  simpa using k

theorem minus (x y : X) : O.q (x-y) = O.q x + O.q y - O.B x y := by
  have m := (O.extra t).2.1 (-1) y
  simp only [neg_one_smul,neg_mul,one_mul,neg_neg] at m
  have n : O.B x (-y) = -O.B x y := map_neg (O.B.right x) y
  rw [sub_eq_add_neg,(O.extra t).2.2,m,n,sub_eq_add_neg]

theorem delta {x y : X} (h : O.q y = O.q x) :
    O.q (y-x) = O.B x x - O.B y x := by
  rw [O.minus t,h,O.self t,two_mul]

end Model

end QIso.Polar

