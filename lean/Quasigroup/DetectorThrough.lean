import Quasigroup.DetectorAction
import Quasigroup.DetectorRealize

/-! Transport maps through two presentations of a common section. Only the outer spaces need specified prime-field structures. -/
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

variable {A : Type i} [AddCommGroup A] [DistribMulAction H A] {p : ℕ} [Fact p.Prime]

attribute [local instance high] both mapsSMul
variable {M : AddSubgroup (A →+ V)} {L : Section H (A →+ V) X}

variable (S : Section H V X) (U : Section H W X)

def bridge (f : A →+ V) (g : A →+ W) :=
  ∀ a, ∃ x, S.rel (f a) x ∧ U.rel (g a) x

def through (p : ℕ) [Fact p.Prime] [Module (ZMod p) A] [Module (ZMod p) W]
    (good : M ≤ maps A S.domain) (ne : ¬M ≤ maps A S.kernel) :
    Reading H M (maps A U.domain) where
  rel := bridge S U
  zero := fun _ => ⟨0,S.zero,U.zero⟩
  sub := by
    intro f f' g g' a b x
    obtain ⟨y,k,h⟩ := a x
    obtain ⟨z,l,r⟩ := b x
    exact ⟨_,S.sub k l,U.sub h r⟩
  equiv := by
    intro h f g e x
    obtain ⟨y,k,l⟩ := e (h⁻¹ • x)
    exact ⟨_,S.equiv h k,U.equiv h l⟩
  lands := by
    intro f g e x
    obtain ⟨y,_,k⟩ := e x
    exact ⟨_,k⟩
  total := by
    intro f hf
    apply realize p (fun a b => ∃ x, S.rel (f a) x ∧ U.rel b x)
    · rw [map_zero]; exact ⟨_,S.zero,U.zero⟩
    · rintro a b c d ⟨y,k,h⟩ ⟨z,l,r⟩
      rw [map_sub]; exact ⟨_,S.sub k l,U.sub h r⟩
    intro a
    obtain ⟨x,k⟩ := good hf a
    obtain ⟨b,h⟩ := U.onto x
    exact ⟨b,x,k,h⟩
  sees := by
    by_contra! t
    apply ne
    intro f hf a
    obtain ⟨x,h,k⟩ := t f hf a
    have e := U.unique k U.zero
    subst x; exact h

end QIso.Detector

