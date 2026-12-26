import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Algebra.Group.Commute.Basic

/-!
# Removing a commuting factor from a commutator
-/
set_option autoImplicit false
namespace QIso.Supplement.PolarPair
universe v
variable {G : Type v} [Group G] {a b c : G} {L : Subgroup G}

theorem closed (m : a ∈ L) (p : b ∈ L) : ⁅a,b⁆ ∈ L :=
  L.mul_mem (L.mul_mem (L.mul_mem m p) (L.inv_mem m)) (L.inv_mem p)

theorem cut_right (m : a ∈ L) (p : b * c ∈ L) (e : Commute a c) : ⁅a,b⁆ ∈ L := by
  have t := closed m p
  rw [commutatorElement_def,mul_inv_rev,←mul_assoc,←mul_assoc,mul_assoc (a*b) c a⁻¹,
    ←e.inv_left.eq,←mul_assoc,mul_inv_cancel_right] at t
  exact t

end QIso.Supplement.PolarPair
