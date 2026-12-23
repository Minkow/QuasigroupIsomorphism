import Quasigroup.IdealPowers
import Quasigroup.NormStep

/-! Quotients by actual two-sided ideals and the maps between them.
We put the involution on a quotient only after proving stability. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Congruence.Filtration
open TwoSidedIdeal
universe u
variable {R : Type u} [Ring R] (I : TwoSidedIdeal R)

abbrev RingAt := I.ringCon.Quotient
abbrev cut : R →+* RingAt I := I.ringCon.mk'

theorem onto : Function.Surjective (cut I) := Layer.scalar_reps I

theorem killed (x : R) : cut I x = 0 ↔ x ∈ I := by
  rw [← map_zero (cut I)]
  exact I.ringCon.eq

variable (J : TwoSidedIdeal R) (le : J ≤ I)

def nextMap (le : J ≤ I) (t : RingAt J) : RingAt I :=
  Quotient.liftOn' t (cut I)
    (fun a b h => I.ringCon.eq.mpr ((I.rel_iff a b).mpr (le ((J.rel_iff a b).mp h))))

def forget (le : J ≤ I) : RingAt J →+* RingAt I where
  toFun := nextMap I J le
  map_one' := rfl
  map_zero' := rfl
  map_add' := by
    intro a b
    obtain ⟨x,rfl⟩ := onto J a
    obtain ⟨y,rfl⟩ := onto J b
    rfl
  map_mul' := by
    intro a b
    obtain ⟨x,rfl⟩ := onto J a
    obtain ⟨y,rfl⟩ := onto J b
    rfl

variable [StarRing R] (hi : Stable I) (hj : Stable J)

def transpose (hi : Stable I) (t : RingAt I) : RingAt I :=
  Quotient.liftOn' t (fun a => cut I (star a)) (by
    intro a b h
    apply I.ringCon.eq.mpr
    rw [I.rel_iff,← star_sub]
    exact hi _ ((I.rel_iff a b).mp h))

def adjoint (hi : Stable I) : StarRing (RingAt I) where
  star := transpose I hi
  star_involutive := by
    intro a
    obtain ⟨x,rfl⟩ := onto I a
    change cut I (star (star x)) = cut I x
    rw [star_star]
  star_add := by
    intro a b
    obtain ⟨x,rfl⟩ := onto I a
    obtain ⟨y,rfl⟩ := onto I b
    change cut I (star (x+y)) = cut I (star x + star y)
    rw [star_add]
  star_mul := by
    intro a b
    obtain ⟨x,rfl⟩ := onto I a
    obtain ⟨y,rfl⟩ := onto I b
    change cut I (star (x*y)) = cut I (star y * star x)
    rw [star_mul]

def step (hi : Stable I) (hj : Stable J) (le : J ≤ I)
    (zero : ∀ x ∈ I, ∀ y ∈ I, x*y ∈ J) :
    letI := adjoint I hi
    letI := adjoint J hj
    Step (RingAt J) (RingAt I) := by
  letI := adjoint I hi
  letI := adjoint J hj
  refine ⟨forget I J le,?_,?_,?_⟩
  · intro a
    obtain ⟨x,rfl⟩ := onto I a
    exact ⟨cut J x,rfl⟩
  · intro t
    obtain ⟨x,rfl⟩ := onto J t
    rfl
  intro a b
  obtain ⟨x,rfl⟩ := onto J a
  obtain ⟨y,rfl⟩ := onto J b
  change cut I x = 0 → cut I y = 0 → cut J (x*y) = 0
  rw [killed,killed,killed]
  exact fun hx hy => zero x hx y hy

end QIso.Congruence.Filtration
