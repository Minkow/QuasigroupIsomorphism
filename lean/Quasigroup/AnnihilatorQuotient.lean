import Quasigroup.RingShape
import Quasigroup.StarReduction

/-! Project a central block by its annihilator, retaining a unital
quotient algebra even before matrix units are available. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.CentralSplit
open MatrixCenter
universe u v w t
variable {A : Type u} [Ring A]

open Congruence.Filtration
variable (F : Type v) [Field F] [Algebra F A]

def annihilator (e : Subalgebra.center F A) : TwoSidedIdeal A := by
  refine TwoSidedIdeal.mk' {x | e.val*x = 0} (mul_zero _) ?_ ?_ ?_ ?_
  · intro x y hx hy
    exact (mul_add _ _ _).trans ((congrArg₂ (· + ·) hx hy).trans (add_zero _))
  · intro x h
    exact (mul_neg _ _).trans ((congrArg Neg.neg h).trans neg_zero)
  · intro x y h
    change e.val*y = 0 at h
    change e.val*(x*y) = 0
    rw [← mul_assoc,← Subalgebra.mem_center_iff.mp e.property x,mul_assoc,h,mul_zero]
  intro x y h
  change e.val*x = 0 at h
  change e.val*(x*y) = 0
  rw [← mul_assoc,h,zero_mul]

theorem vanishes (e : Subalgebra.center F A) (x : A) :
    x ∈ annihilator F e ↔ e.val*x = 0 :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _

section
variable {B : Type w} [Ring B] (J : TwoSidedIdeal A) (π : A →+* B)
    (ker : ∀ x, x ∈ J ↔ π x = 0)

include ker in
theorem equal (x y : A) : cut J x = cut J y ↔ π x = π y := by
  rw [← sub_eq_zero,← map_sub,killed,ker,map_sub,sub_eq_zero]

def factor (ker : ∀ x, x ∈ J ↔ π x = 0) : RingAt J →+* B where
  toFun t := Quotient.liftOn' t π (fun a b h =>
    (equal J π ker a b).mp (J.ringCon.eq.mpr h))
  map_one' := map_one π
  map_zero' := map_zero π
  map_add' := by
    intro a b
    obtain ⟨x,rfl⟩ := onto J a
    obtain ⟨y,rfl⟩ := onto J b
    exact map_add π _ _
  map_mul' := by
    intro a b
    obtain ⟨x,rfl⟩ := onto J a
    obtain ⟨y,rfl⟩ := onto J b
    exact map_mul π _ _

def identify (ker : ∀ x, x ∈ J ↔ π x = 0) (surj : Function.Surjective π) :
    RingAt J ≃+* B := by
  refine RingEquiv.ofBijective (factor J π ker) ⟨?_,?_⟩
  · intro a b
    obtain ⟨x,rfl⟩ := onto J a
    obtain ⟨y,rfl⟩ := onto J b
    exact (equal J π ker x y).mpr
  intro y
  obtain ⟨x,rfl⟩ := surj y
  exact ⟨cut J x,rfl⟩

end
end QIso.CentralSplit
