import Quasigroup.AxisStepsBuild
import Quasigroup.InducedFlag

/-! A minimal invariant domain surjecting onto a chosen simple section. Every proper invariant subdomain then maps to zero. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Detector
open Gluing Tensor AxisSteps
universe u v w t i j
variable {H : Type u} [Group H]
    {V : Type v} [AddCommGroup V] [DistribMulAction H V]
    {X : Type w} [AddCommGroup X] [DistribMulAction H X]
    {W : Type t} [AddCommGroup W] [DistribMulAction H W]
    {R : Section H V X} {D E : AddSubgroup V} {B : AddSubgroup W}
set_option maxHeartbeats 720000

structure Carrier (R : Section H V X) (D : AddSubgroup V) : Prop where
  inv : InvariantUnder H D
  le : D ≤ R.domain
  full : ∀ y, ∃ x ∈ D, R.rel x y
  kill : ∀ C < D, InvariantUnder H C → C ≤ R.kernel

theorem minimal [Finite V] (R : Section H V X) (sx : Simple H X) :
    ∃ D, Carrier R D := by
  letI : Finite (AddSubgroup V) :=
    Finite.of_injective (fun K : AddSubgroup V => (K : Set V)) SetLike.coe_injective
  let s := {A : AddSubgroup V | InvariantUnder H A ∧ A ≤ R.domain ∧ R.image A = ⊤}
  have top : R.domain ∈ s := by
    refine ⟨R.domain_stable,le_rfl,eq_top_iff.mpr ?_⟩
    intro y _
    obtain ⟨x,h⟩ := R.onto y
    exact ⟨x,⟨y,h⟩,h⟩
  obtain ⟨D,⟨i,l,f⟩,m⟩ := s.toFinite.exists_minimal ⟨_,top⟩
  refine ⟨D,i,l,fun y => f.ge (AddSubgroup.mem_top y),?_⟩
  intro C c h
  rcases sx.2 _ (R.image_stable h) with z|a
  · intro x hx
    obtain ⟨y,r⟩ := l (c.le hx)
    have hy := z.le (show y ∈ R.image C from ⟨x,hx,r⟩)
    rw [AddSubgroup.mem_bot] at hy
    subst y; exact r
  exact False.elim (c.not_ge (m ⟨h,c.le.trans l,a⟩ c.le))

theorem Carrier.detect (d : Carrier R D) {C : AddSubgroup V} (h : InvariantUnder H C)
    (move : ∃ x ∈ D, x ∉ C) : D ⊓ C ≤ R.kernel := by
  apply d.kill
  · exact lt_of_le_not_ge inf_le_left (fun k => by
      obtain ⟨x,hx,ne⟩ := move
      exact ne (k hx).2)
  · exact fun g x a => ⟨d.inv g x a.1,h g x a.2⟩

def In (H : Type u) [Group H] {V : Type v} [AddCommGroup V] [DistribMulAction H V]
    (D : AddSubgroup V) (X : Type w) [AddCommGroup X] [DistribMulAction H X] :=
  ∃ R : Section H V X, R.domain ≤ D

end QIso.Detector

