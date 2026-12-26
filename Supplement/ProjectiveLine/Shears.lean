import Supplement.ProjectiveLine.Chart

/-!
# Translations and square multipliers in dimension two

The interchange with coefficients a and -1/a is a product of
three transvections. Composing two interchanges gives a diagonal
element without any determinant calculation in a chosen basis.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.ProjectiveLine
open Module Submodule Recognition Realization Isometry
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]

variable [Finite K] [Finite V] (large : 3 < Nat.card K)

include large in
theorem separate : Separates (Special K V) := by
  rw [Recognition.Special,special_derived_of (Or.inr large)]
  exact det_separates

include large in
theorem shift {x y : V} (a : Apart K x y) (c : K) :
    ∃ g : Special K V, g.val x = x ∧ g.val y = c • x + y := by
  obtain ⟨f,t,h⟩ := functional a
  have l := t x (Submodule.mem_span_singleton_self _)
  obtain ⟨p,hp⟩ := CharP.exists K
  letI := hp
  letI := Fintype.ofFinite K
  obtain ⟨_,prime,_⟩ := FiniteField.card K p
  letI : Fact p.Prime := ⟨prime⟩
  have k : f (c • x) = 0 := by rw [map_smul,l,smul_zero]
  have m : shear (c • x) f k ∈ Special K V := by
    rw [Recognition.Special,special_derived_of (Or.inr large)]
    exact det_shear p _ _ k
  refine ⟨⟨_,m⟩,?_,?_⟩
  · change x + f x • (c • x) = x
    rw [l,zero_smul,add_zero]
  change y + f y • (c • x) = c • x + y
  rw [h,one_smul,add_comm]

namespace Chart
variable (C : Chart K V)
include large

theorem interchange {a : K} (n : a ≠ 0) :
    ∃ g : Special K V, g.val C.x = (-a⁻¹) • C.y ∧ g.val C.y = a • C.x := by
  obtain ⟨g,r,s⟩ := shift large C.apart a
  obtain ⟨h,u,w⟩ := shift large (C.apart.flip C.nz) (-a⁻¹)
  have v : h.val (g.val C.y) = a • C.x := by
    rw [s,map_add,map_smul,w,u,smul_add,smul_smul,mul_neg,mul_inv_cancel₀ n,
      neg_one_smul,add_right_comm,neg_add_cancel,zero_add]
  refine ⟨g*h*g,?_,?_⟩
  · change g.val (h.val (g.val C.x)) = _
    rw [r,w,map_add,map_smul,s,r,smul_add,smul_smul,neg_mul,inv_mul_cancel₀ n,
      neg_one_smul,add_right_comm,neg_add_cancel,zero_add]
  change g.val (h.val (g.val C.y)) = _
  rw [v,map_smul,r]

theorem diagonal {a : K} (n : a ≠ 0) :
    ∃ g : Special K V, g.val C.x = a • C.x ∧ g.val C.y = a⁻¹ • C.y := by
  obtain ⟨g,r,s⟩ := C.interchange large n
  obtain ⟨h,t,u⟩ := C.interchange large one_ne_zero
  rw [one_smul] at u
  rw [inv_one,neg_one_smul] at t
  have e : h.val.symm C.y = -C.x := h.val.symm_apply_eq.mpr (by rw [map_neg,t,neg_neg])
  refine ⟨g*h⁻¹,?_,?_⟩
  · change g.val (h.val.symm C.x) = _
    rw [h.val.symm_apply_eq.mpr u.symm,s]
  change g.val (h.val.symm C.y) = _
  rw [e,map_neg,r,neg_smul,neg_neg]

end Chart
end QIso.Supplement.ProjectiveLine
