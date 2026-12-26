import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Algebra.Group.Commute.Basic

/-!
# Commutators with commuting extra factors

Only cross commutation is needed. The two extra factors may fail
to commute with each other.
-/
set_option autoImplicit false
namespace QIso.Supplement.PolarPair
universe v
variable {G : Type v} [Group G] {a b c x y z : G} {L : Subgroup G}

theorem cross (xa : Commute x a) (xb : Commute x b) (ya : Commute y a) (yb : Commute y b) :
    ⁅a*x,b*y⁆ = ⁅a,b⁆ * ⁅x,y⁆ := by
  rw [commutatorElement_def,commutatorElement_def,commutatorElement_def,
    xb.mul_mul_mul_comm,mul_inv_rev,mul_inv_rev,xa.inv_left.inv_right.eq,yb.inv_left.inv_right.eq,
    (xa.mul_left ya).inv_right.mul_mul_mul_comm,
    ((xb.mul_left yb).mul_left xb.inv_left).inv_right.mul_mul_mul_comm]

theorem bracket (p : Commute x a) (q : Commute x b) : Commute x ⁅a,b⁆ := by
  rw [commutatorElement_def]
  exact ((p.mul_right q).mul_right p.inv_right).mul_right q.inv_right

theorem triple_split (xa : Commute x a) (xb : Commute x b) (xc : Commute x c)
    (ya : Commute y a) (yb : Commute y b) (yc : Commute y c)
    (za : Commute z a) (zb : Commute z b) (zc : Commute z c) (t : Commute ⁅x,y⁆ z) :
    ⁅⁅a*x,b*y⁆,c*z⁆ = ⁅⁅a,b⁆,c⁆ := by
  rw [cross xa xb ya yb,cross (bracket (bracket xa xb).symm (bracket ya yb).symm).symm
    (bracket xc.symm yc.symm).symm (bracket za zb) zc,t.commutator_eq,mul_one]

theorem closed (m : a ∈ L) (p : b ∈ L) : ⁅a,b⁆ ∈ L :=
  L.mul_mem (L.mul_mem (L.mul_mem m p) (L.inv_mem m)) (L.inv_mem p)

theorem cut_right (m : a ∈ L) (p : b * c ∈ L) (e : Commute a c) : ⁅a,b⁆ ∈ L := by
  have t := closed m p
  rw [commutatorElement_def,mul_inv_rev,←mul_assoc,←mul_assoc,mul_assoc (a*b) c a⁻¹,
    ←e.inv_left.eq,←mul_assoc,mul_inv_cancel_right] at t
  exact t

end QIso.Supplement.PolarPair
