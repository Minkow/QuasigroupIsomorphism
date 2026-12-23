import Quasigroup.CornerParameter

/-! Off-block root groups need only the two additive parameter
laws. No choice of eigenvectors or extension of the matrix field enters here. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Corners
universe u v w
variable {I : Type v} {R : Type u} [Ring R] {C : Type w} [Group C]
    {i j k : I}

variable {z : ℤ} {ρ : C →* R} {s t g : C}
variable {d : I → C}
variable {X : I → I → C}
variable {M : Type*} [AddCommGroup M]
local notation "End" => AddMonoid.End
variable {L T : End M}

structure RootParameters (L T : End M) (a b : C) (φ : M → C) : Prop where
  addition : ∀ x y, φ (x+y) = φ x * φ y
  comm : Commute a b
  left : ∀ x, φ (L x)*a = a*φ x
  right : ∀ x, φ (T x)*b⁻¹ = b⁻¹*φ x
  law : ParameterLaw L T

namespace RootParameters
variable {a b : C} {φ : M → C} (u : RootParameters L T a b φ)
include u

theorem forward {x : M} (e : L x = T x) : Commute (a*b) (φ x) := by
  have t : b*φ (T x) = φ x*b := by
    rw [←mul_inv_eq_iff_eq_mul,mul_assoc,u.right,mul_inv_cancel_left]
  rw [u.comm.eq]
  change b*a*φ x = _
  rw [mul_assoc,←u.left,e,←mul_assoc,t,mul_assoc]

theorem backward {x : M} (e : L (T x) = x) : Commute (a⁻¹*b) (φ x) := by
  have t : Commute (a*b⁻¹) (φ x) := by
    change a*b⁻¹*φ x = _
    rw [mul_assoc,←u.right,←mul_assoc,←u.left,e,mul_assoc]
  have v := t.inv_left
  rw [mul_inv_rev,inv_inv,←u.comm.inv_left.eq] at v
  exact v

theorem change (x : M) : ⁅a,φ x⁆ = φ (L x-x) := by
  rw [commutatorElement_def,←u.left,mul_inv_cancel_right,mul_inv_eq_iff_eq_mul,
    ←u.addition,sub_add_cancel]

omit u in
theorem belongs {d : I → C} (h : RootParameters L T (d i) (d j) φ) (x : M) :
    φ x ∈ twoSites d i j := by
  obtain ⟨w,k⟩ := h.law.onto x
  obtain ⟨y,z,ey,ez,rfl⟩ := h.law.split w
  change L (y+z)-(y+z) = x at k
  rw [←k,map_add,add_sub_add_comm,h.addition]
  exact Subgroup.mul_mem _
    (Subgroup.subset_closure ⟨φ y,h.change y,.inl (h.forward ey)⟩)
    (Subgroup.subset_closure ⟨φ z,h.change z,.inr (h.backward ez)⟩)

end RootParameters

end QIso.Corners
