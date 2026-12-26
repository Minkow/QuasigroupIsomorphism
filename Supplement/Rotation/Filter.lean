import Supplement.Rotation.Signs

/-!
# Separating an elementary factor by two conjugations

The two diagonal elements commute. Both invert the distinguished
factor. The first fixes the outer factors of the packet, and the
second fixes its first two factors. The packet factors need not
commute with each other.
-/
noncomputable section
set_option autoImplicit false
namespace QIso.Supplement.Rotation
open Subgroup
universe u
variable {G : Type u} [Group G] {H : Subgroup G} {r s x y z b v : G}

theorem fixed (h : Commute r x) : MulAut.conj r x = x :=
  mul_inv_eq_iff_eq_mul.mpr h.eq

theorem inner (h : Commute s r) (a : Commute r x) (d : Commute r z)
    (p : Commute s x) (q : Commute s y) :
    Commute s (MulAut.conj r (x*y*z) * (x*y*z)⁻¹) := by
  rw [map_mul,map_mul,fixed a,fixed d,mul_inv_rev,mul_inv_rev,←mul_assoc,
    mul_inv_cancel_right,MulAut.conj_apply]
  exact (p.mul_right ((h.mul_right q).mul_right h.inv_right)).mul_right
    (q.inv_right.mul_right p.inv_right)

theorem conjugate (h : r ∈ H) (k : x ∈ H) : MulAut.conj r x ∈ H :=
  H.mul_mem (H.mul_mem h k) (H.inv_mem h)

theorem isolate (h : r ∈ H) (k : s ∈ H)
    (m : v*b ∈ H) (a : Commute v b) (d : MulAut.conj r v = v⁻¹)
    (e : MulAut.conj s v = v⁻¹) (c : Commute s (MulAut.conj r b * b⁻¹)) :
    v^4 ∈ H := by
  rw [a.eq] at m
  let t := MulAut.conj r b * b⁻¹
  have w : t * (v⁻¹*v⁻¹) ∈ H := by
    rw [←H.mul_mem_cancel_right m,←mul_assoc, mul_assoc t,
      (a.inv_left.mul_left a.inv_left).eq,←mul_assoc]
    unfold t
    rw [inv_mul_cancel_right,mul_assoc,mul_assoc,inv_mul_cancel,mul_one,←d,←map_mul]
    exact conjugate h m
  have u := conjugate k w
  rw [map_mul,show MulAut.conj s t = t from fixed c,map_mul,map_inv,e,inv_inv] at u
  have l := H.mul_mem (H.inv_mem w) u
  rw [mul_inv_rev,mul_assoc,inv_mul_cancel_left,mul_inv_rev,inv_inv,←sq,←sq,←pow_mul] at l
  exact l

end QIso.Supplement.Rotation
