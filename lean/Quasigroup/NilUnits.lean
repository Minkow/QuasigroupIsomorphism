import Quasigroup.Congruence

/-! Lifting units and conjugacies through a nil ideal in an
associative ring. Left and right inverses are constructed separately. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Congruence
universe u v
variable {R : Type u} {B : Type v} [Ring R] [Ring B]

variable (π : R →+* B) (onto : Function.Surjective π)
    (nil : ∀ x, π x = 0 → IsNilpotent x)

include nil in
theorem near_identity (a : R) (h : π a = 1) : IsUnit a := by
  have t : π (a-1) = 0 := by rw [map_sub,map_one,h,sub_self]
  simpa using (nil _ t).isUnit_add_one

include onto nil

theorem unit_from_image (a : R) (u : Bˣ) (ha : π a = u) : IsUnit a := by
  obtain ⟨b,hb⟩ := onto ((u⁻¹:Bˣ):B)
  obtain ⟨m,hm⟩ := near_identity π nil (a*b) (by rw [map_mul,ha,hb,Units.mul_inv])
  obtain ⟨n,hn⟩ := near_identity π nil (b*a) (by rw [map_mul,ha,hb,Units.inv_mul])
  have right : a * (b * (↑m⁻¹ : R)) = 1 := by rw [← mul_assoc,← hm,Units.mul_inv]
  have left : (↑n⁻¹ : R) * b * a = 1 := by rw [mul_assoc,← hn,Units.inv_mul]
  rw [left_inv_eq_right_inv left right] at left
  exact ⟨⟨a,_,right,left⟩,rfl⟩

theorem units_onto : Function.Surjective (Units.map π.toMonoidHom) := by
  intro u
  obtain ⟨a,ha⟩ := onto (u:B)
  obtain ⟨w,rfl⟩ := unit_from_image π onto nil a u ha
  exact ⟨w,Units.ext ha⟩

theorem match_projections (e f : R) (he : e*e=e) (hf : f*f=f)
    (I : TwoSidedIdeal R) (ker : ∀ t, t ∈ I ↔ π t = 0)
    (v : Bˣ) (matchq : π e * v = v * π f) :
    ∃ u : Rˣ, Units.map π.toMonoidHom u = v ∧ e*u = u*f := by
  obtain ⟨w,rfl⟩ := units_onto π onto nil v
  let g := (w:R) * f * (↑w⁻¹:R)
  have hg : g*g=g := by
    unfold g
    rw [mul_assoc,← mul_assoc (↑w⁻¹:R),← mul_assoc (↑w⁻¹:R),Units.inv_mul,one_mul,
      ← mul_assoc, mul_assoc (w:R),hf]
  have me : π (g-e) = 0 := by
    change π e * π w = π w * π f at matchq
    unfold g
    rw [map_sub,map_mul,map_mul,← matchq,mul_assoc,← map_mul,Units.mul_inv,map_one,mul_one,sub_self]
  obtain ⟨s,hs,t⟩ := conjugate he hg I (fun x h => nil x ((ker _).mp h)) ((ker _).mpr me)
  have si : Units.map π.toMonoidHom s = 1 := by
    have e₀ := (ker _).mp hs
    rw [map_sub,map_one,sub_eq_zero] at e₀
    exact Units.ext e₀
  refine ⟨s*w,by rw [map_mul,si,one_mul],?_⟩
  rw [Units.val_mul,← mul_assoc,t,mul_assoc]
  have gw : g*(w:R) = w*f := by unfold g; rw [mul_assoc,Units.inv_mul,mul_one]
  rw [gw,mul_assoc]

end QIso.Congruence
