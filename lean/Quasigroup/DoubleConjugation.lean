import Quasigroup.CentralWeight
import Mathlib.Tactic.Group

/-! An exact group identity for the Jacobi calculation. Compare the
two orders of conjugation before passing to an abelian layer. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Weighted
open Subgroup Separation
universe u v w
variable {G : Type u} [Group G] {x y z : G}

def byElt (x z : G) := x*z*x⁻¹

theorem by_mul (x y z : G) : byElt x (y*z) = byElt x y * byElt x z := by
  unfold byElt
  group

theorem by_fixed (h : Commute x y) : byElt x y = y := by
  rw [byElt,h.eq,mul_inv_cancel_right]

theorem by_comm (x z : G) : byElt x z = ⁅x,z⁆*z := by
  rw [byElt,commutatorElement_def,inv_mul_cancel_right]

theorem twice (x y z : G) :
    byElt x (byElt y z) = ⁅x,⁅y,z⁆⁆ * (⁅y,z⁆ * (⁅x,z⁆ * z)) := by
  rw [by_comm y,by_mul,by_comm x ⁅y,z⁆,by_comm x z,mul_assoc]

theorem switch (x y z : G) :
    byElt x (byElt y z) = byElt ⁅x,y⁆ (byElt y (byElt x z)) := by
  simp only [byElt,commutatorElement_def]
  group

theorem jacobi_exact
    (p : Commute ⁅x,y⁆ ⁅y,⁅x,z⁆⁆) (q : Commute ⁅x,y⁆ ⁅x,z⁆)
    (r : Commute ⁅x,y⁆ ⁅y,z⁆) (a : Commute ⁅⁅x,y⁆,z⁆ ⁅x,z⁆)
    (b : Commute ⁅⁅x,y⁆,z⁆ ⁅y,z⁆) (c : Commute ⁅x,z⁆ ⁅y,z⁆) :
    ⁅x,⁅y,z⁆⁆ = ⁅y,⁅x,z⁆⁆ * ⁅⁅x,y⁆,z⁆ := by
  have e := switch x y z
  rw [twice x y z,twice y x z,by_mul,by_fixed p,by_mul,by_fixed q,by_mul,by_fixed r,by_comm] at e
  rw [←mul_assoc ⁅y,z⁆ ⁅⁅x,y⁆,z⁆,←b.eq,mul_assoc ⁅⁅x,y⁆,z⁆,
    ←mul_assoc ⁅x,z⁆ ⁅⁅x,y⁆,z⁆,←a.eq,mul_assoc ⁅⁅x,y⁆,z⁆,
    ←mul_assoc ⁅x,z⁆ ⁅y,z⁆,c.eq,mul_assoc ⁅y,z⁆,
    ←mul_assoc ⁅y,⁅x,z⁆⁆ ⁅⁅x,y⁆,z⁆] at e
  exact mul_right_cancel e

end QIso.Weighted
