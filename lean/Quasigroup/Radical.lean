import Quasigroup.Congruence
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! The obstruction in a single quotient by a radical power. Work in
the quotient ring E/R^(i+1), where J = R^i/R^(i+1) has square zero. -/
namespace QIso.Congruence
noncomputable section
variable {R : Type*} [Ring R] [StarRing R]

structure Layer (R : Type*) [Ring R] [StarRing R] where
  J : TwoSidedIdeal R
  stable : ∀ {y}, y ∈ J → star y ∈ J
  square : ∀ {y z}, y ∈ J → z ∈ J → y*z = 0

namespace Layer
variable (L : Layer R)

def traces : AddSubgroup R :=
  AddSubgroup.ofSub {z | ∃ y ∈ L.J, z = y + star y}
    ⟨0,0,L.J.zero_mem,by simp⟩
    (by
      rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
      exact ⟨a-b,L.J.sub_mem ha hb,by rw [star_sub]; abel⟩)

def cls := QuotientAddGroup.mk' L.traces

theorem cls_zero (z : R) :
    L.cls z = 0 ↔ ∃ y ∈ L.J, z = y + star y := by
  change QuotientAddGroup.mk' _ _ = 0 ↔ _
  rw [← AddMonoidHom.mem_ker, QuotientAddGroup.ker_mk']
  rfl

theorem twice_zero {z : R} (hz : z ∈ L.J) (hs : star z = z) : L.cls z + L.cls z = 0 := by
  rw [← map_add,cls_zero]
  exact ⟨z,hz,by rw [hs]⟩

/-- For odd characteristic choose a preimage of multiplication by two
inside the fixed space. In characteristic two no such division is made. -/
theorem odd_zero {z : R} (r : ℕ) (hr : (r+r) • z = z)
    (hz : z ∈ L.J) (hs : star z = z) : L.cls z = 0 := by
  have h : (r+r) • L.cls z = 0 := by
    rw [add_smul, ← smul_add,L.twice_zero hz hs,smul_zero]
  simpa only [← map_nsmul, hr] using h

theorem preserve (a : R) {z : R} (hz : z ∈ L.J) (hs : star z = z) :
    sandwich a z ∈ L.J ∧ star (sandwich a z) = sandwich a z := by
  refine ⟨L.J.mul_mem_right _ _ (L.J.mul_mem_left _ _ hz), ?_⟩
  simp only [sandwich,star_mul,star_star,hs,mul_assoc]

theorem sandwich_add (a y z : R) : sandwich a (y+z) = sandwich a y + sandwich a z := by
  simp only [sandwich,mul_add,add_mul]

theorem sandwich_sub (a y z : R) : sandwich a (y-z) = sandwich a y - sandwich a z := by
  simp only [sandwich,mul_sub,sub_mul]

theorem well_defined (a : R) {z t : R} (h : L.cls z = L.cls t) :
    L.cls (sandwich a z) = L.cls (sandwich a t) := by
  rw [← sub_eq_zero,← map_sub,cls_zero] at h
  rw [← sub_eq_zero,← map_sub,← sandwich_sub,cls_zero]
  obtain ⟨y,hy,h⟩ := h
  rw [h,sandwich_add]
  exact ⟨sandwich a y,L.J.mul_mem_right _ _ (L.J.mul_mem_left _ _ hy),
    by simp only [sandwich,star_mul,star_star,mul_assoc]⟩

/-- The two cross terms form one trace. This is the scalar additivity
which makes the obstruction a module, even in characteristic two. -/
theorem additive (a b : R) {z : R} (hz : z ∈ L.J) (hs : star z = z) :
    L.cls (sandwich (a+b) z) = L.cls (sandwich a z) + L.cls (sandwich b z) := by
  rw [← map_add, ← sub_eq_zero, ← map_sub, cls_zero]
  refine ⟨star a * z * b, L.J.mul_mem_right _ _ (L.J.mul_mem_left _ _ hz),?_⟩
  simp only [sandwich,star_add,star_mul,star_star,hs]
  noncomm_ring

theorem scalar_mod (a t z : R) (ht : z*t = 0) (hz : z ∈ L.J) (hs : star z = z) :
    L.cls (sandwich (a+t) z) = L.cls (sandwich a z) := by
  have h : sandwich t z = 0 := by rw [sandwich, mul_assoc, ht,mul_zero]
  rw [L.additive a t hz hs,h,map_zero,add_zero]

theorem right_law (a b z : R) :
    L.cls (sandwich b (sandwich a z)) = L.cls (sandwich (a*b) z) := by rw [sandwich_mul]

def bump (y : R) (h : y ∈ L.J) : Rˣ where
  val := 1+y
  inv := 1-y
  val_inv := by rw [mul_sub,mul_one,add_mul,one_mul,L.square h h,add_zero,add_sub_cancel_right]
  inv_val := by rw [sub_mul,one_mul,mul_add,mul_one,L.square h h,add_zero,add_sub_cancel_right]

theorem bump_norm (y : R) (hy : y ∈ L.J) : norm (L.bump y hy) - 1 = y + star y := by
  change star (1+y) * (1+y) - 1 = _
  rw [star_add,star_one,add_mul,one_mul,mul_add,mul_one,L.square (L.stable hy) hy]
  abel

/-- Vanishing is equivalent to an actual lift. This is an iff, including
the negative branch of the congruence calculation. -/
theorem obstruction (x : Rˣ) (h : R) :
    L.cls (defect x h) = 0 ↔ ∃ y, ∃ hy : y ∈ L.J, norm (L.bump y hy * x) = h := by
  rw [cls_zero]
  constructor
  · rintro ⟨y,hy,he⟩
    exact ⟨y,hy, (exact_lift _ _ _).mpr ((L.bump_norm y hy).trans he.symm)⟩
  · rintro ⟨y,hy,he⟩
    exact ⟨y,hy,((exact_lift _ _ _).mp he).symm.trans (L.bump_norm _ _)⟩

theorem affine (g x : Rˣ) (h : R) :
    L.cls (defect (g*x) h) = L.cls (sandwich ((g⁻¹:Rˣ):R) (defect x h)) +
      L.cls (norm g⁻¹ - 1) := by rw [affine_defect,map_add]

theorem kernel (y : R) (hy : y ∈ L.J) :
    norm (L.bump y hy) = 1 ↔ y + star y = 0 := by
  rw [← sub_eq_zero, L.bump_norm]

end Layer
end
end QIso.Congruence
