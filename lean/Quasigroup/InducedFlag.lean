import Quasigroup.ModuleSection
import Mathlib.FieldTheory.Finiteness

/-! Pull a flag through an arbitrary subquotient. Its new factors
are subquotients of the corresponding old factors, even when one
or more consecutive spaces coincide. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Tensor
open Gluing
universe u v w t r s
variable {G : Type u} [Group G]
  {X : Type v} [AddCommGroup X] [DistribMulAction G X]
  {Y : Type w} [AddCommGroup Y] [DistribMulAction G Y]
  {Z : Type t} [AddCommGroup Z] [DistribMulAction G Z]
  {W : Type r} [AddCommGroup W] [DistribMulAction G W]

namespace Section
variable (R : Section G X Y) {D E : AddSubgroup X}

include R in
theorem dimension [Finite X] [Finite Y] (p : ℕ) [Fact p.Prime]
    [Module (ZMod p) X] [Module (ZMod p) Y] :
    Module.finrank (ZMod p) Y ≤ Module.finrank (ZMod p) X := by
  letI : FiniteDimensional (ZMod p) X := Module.Finite.of_finite
  letI : FiniteDimensional (ZMod p) Y := Module.Finite.of_finite
  have a := R.size
  rw [Module.natCard_eq_pow_finrank (K := ZMod p) (V := X),
    Module.natCard_eq_pow_finrank (K := ZMod p) (V := Y)] at a
  exact (Nat.pow_le_pow_iff_right Finite.one_lt_card).mp a

def image (D : AddSubgroup X) : AddSubgroup Y where
  carrier := {y | ∃ x ∈ D, R.rel x y}
  zero_mem' := ⟨_,D.zero_mem,R.zero⟩
  add_mem' := by
    rintro _ _ ⟨_,h,a⟩ ⟨_,k,b⟩
    exact ⟨_,D.add_mem h k,R.add a b⟩
  neg_mem' := by rintro _ ⟨_,h,a⟩; exact ⟨_,D.neg_mem h,R.neg a⟩

theorem image_stable (h : InvariantUnder G D) : InvariantUnder G (R.image D) := by
  rintro g _ ⟨x,hx,t⟩
  exact ⟨_,h g _ hx,R.equiv g t⟩

theorem image_mono (le : D ≤ E) : R.image D ≤ R.image E := by
  rintro _ ⟨x,hx,t⟩
  exact ⟨_,le hx,t⟩

theorem image_bot : R.image ⊥ = ⊥ := by
  ext y
  rw [AddSubgroup.mem_bot]
  constructor
  · rintro ⟨x,h,t⟩
    rw [AddSubgroup.mem_bot] at h
    subst x
    exact R.unique t R.zero
  rintro rfl
  exact (R.image ⊥).zero_mem

theorem image_top : R.image ⊤ = ⊤ := by
  ext y
  obtain ⟨x,h⟩ := R.onto y
  exact iff_of_true ⟨x,AddSubgroup.mem_top _,h⟩ (AddSubgroup.mem_top _)

/-- The preimage of the induced step is (D ∩ domain) + kernel. -/
theorem formula (D : AddSubgroup X) (x : X) :
    (∃ y ∈ R.image D, R.rel x y) ↔ x ∈ (D ⊓ R.domain) ⊔ R.kernel := by
  rw [AddSubgroup.mem_sup]
  constructor
  · rintro ⟨y,⟨z,hz,h⟩,k⟩
    exact ⟨z,⟨hz,_,h⟩,x-z,(R.congruent k h).mpr rfl,add_sub_cancel _ _⟩
  rintro ⟨z,⟨hz,y,t⟩,b,hb,rfl⟩
  refine ⟨y,⟨_,hz,t⟩,?_⟩
  simpa only [add_zero] using R.add t (show R.rel b 0 from hb)

variable (T : Section G X Z) (U : Section G Y W)
    (low : R.image T.kernel ≤ U.kernel) (high : U.domain ≤ R.image T.domain)

/-- Any quotient on the new side between the two induced steps
is a subquotient of the old section. -/
def induced : Section G Z W where
  rel z w := ∃ x y, T.rel x z ∧ R.rel x y ∧ U.rel y w
  zero := ⟨_,_,T.zero,R.zero,U.zero⟩
  sub := by
    rintro _ _ _ _ ⟨_,_,a,b,c⟩ ⟨_,_,d,e,f⟩
    exact ⟨_,_,T.sub a d,R.sub b e,U.sub c f⟩
  equiv := by
    rintro g _ _ ⟨_,_,a,b,c⟩
    exact ⟨_,_,T.equiv g a,R.equiv g b,U.equiv g c⟩
  unique := by
    rintro _ _ _ ⟨x,y,a,b,c⟩ ⟨x',y',d,e,f⟩
    exact (U.congruent c f).mp (low ⟨_,(T.congruent a d).mpr rfl,R.sub b e⟩)
  onto w := by
    obtain ⟨y,k⟩ := U.onto w
    obtain ⟨x,⟨z,h⟩,t⟩ := high (show y ∈ U.domain from ⟨w,k⟩)
    exact ⟨z,x,y,h,t,k⟩

include low high in
theorem inherited [Finite Z] : Nat.card W ≤ Nat.card Z :=
  (R.induced T U low high).size

end Section
end QIso.Tensor
