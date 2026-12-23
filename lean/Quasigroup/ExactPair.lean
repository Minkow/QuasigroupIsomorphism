import Quasigroup.FlagInheritance

/-! Transfer a right-exact equivariant pair through a section.
The incoming map need not be injective. This suffices for tensor
splitting on either side. -/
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

def graphOf (f : X →+ Y) (onto : Function.Surjective f)
    (eqv : ∀ (g : G) x, f (g • x) = g • f x) : Section G X Y where
  rel x y := f x = y
  zero := map_zero _
  sub h k := by rw [map_sub,h,k]
  equiv g _ _ t := by rw [eqv,t]
  unique a b := a.symm.trans b
  onto := onto

end Section

structure Pair (G : Type u) [Group G] (Z : Type t) [AddCommGroup Z] [DistribMulAction G Z]
    (X : Type v) [AddCommGroup X] [DistribMulAction G X]
    (W : Type r) [AddCommGroup W] [DistribMulAction G W] where
  left : Z →+ X
  right : X →+ W
  left_eq : ∀ (g : G) z, left (g • z) = g • left z
  right_eq : ∀ (g : G) x, right (g • x) = g • right x
  onto : Function.Surjective right
  exact : ∀ x, right x = 0 ↔ ∃ z, left z = x

namespace Pair
variable (L : Pair G Z X W) (R : Section G X Y)

def outer : Section G X W := Section.graphOf L.right L.onto L.right_eq

abbrev step := R.image L.outer.kernel

theorem stable : InvariantUnder G (L.step R) :=
  R.image_stable L.outer.kernel_stable

theorem inside (y : Y) : y ∈ L.step R ↔ ∃ z, R.rel (L.left z) y := by
  constructor
  · rintro ⟨x,h,k⟩
    obtain ⟨z,rfl⟩ := (L.exact x).mp h
    exact ⟨z,k⟩
  rintro ⟨z,h⟩
  exact ⟨_,(L.exact _).mpr ⟨z,rfl⟩,h⟩

def lower : letI := Section.subAction (L.stable R)
    Section G Z (L.step R) := by
  letI := Section.subAction (L.stable R)
  refine {
    rel := fun z y => R.rel (L.left z) y.val
    zero := by rw [map_zero]; exact R.zero
    sub := ?_
    equiv := ?_
    unique := fun a b => Subtype.ext (R.unique a b)
    onto := fun y => (L.inside R _).mp y.property }
  · intro _ _ _ _ h k
    rw [map_sub]
    exact R.sub h k
  intro g _ _ h
  rw [L.left_eq]
  exact R.equiv g h

def upper (P : Patch G Y) :
    letI := (P.bySpace (L.stable R)).act
    Section G W (Y ⧸ L.step R) := by
  letI := (P.bySpace (L.stable R)).act
  refine R.induced L.outer (Section.quotient (L.stable R) P) ?_ ?_
  · rw [Section.quotient_kernel]
  have h : L.outer.domain = ⊤ := by
    ext x
    exact iff_of_true ⟨_,rfl⟩ (AddSubgroup.mem_top _)
  rw [h,R.image_top]
  exact le_top

def lowerCall (P : Patch G Y) :
    letI := P.subaction (L.stable R)
    Section (P.through (L.stable R)) Z (L.step R) :=
  letI := Section.subAction (L.stable R)
  (L.lower R).restrict (P.through (L.stable R))

end Pair
end QIso.Tensor
