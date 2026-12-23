import Quasigroup.DetectorMinimal

/-! An invariant linear relation may have many possible readings. If some vector admits no zero reading, it still transports the entire simple section. -/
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

structure Reading (H : Type u) [Group H] {V : Type v} [AddCommGroup V] [DistribMulAction H V]
    {W : Type t} [AddCommGroup W] [DistribMulAction H W] (D : AddSubgroup V) (B : AddSubgroup W) where
  rel : V → W → Prop
  zero : rel 0 0
  sub : ∀ {x y a b}, rel x a → rel y b → rel (x-y) (a-b)
  equiv : ∀ g : H, ∀ {x a}, rel x a → rel (g • x) (g • a)
  lands : ∀ {x a}, rel x a → a ∈ B
  total : ∀ x ∈ D, ∃ a, rel x a
  sees : ∃ x ∈ D, ¬rel x 0

namespace Reading
variable (t : Reading H D B)

def blind : AddSubgroup V := AddSubgroup.ofSub {x | t.rel x 0} ⟨0,t.zero⟩ (by
  intro x a y b
  change t.rel (x + -y) 0
  simpa [sub_eq_add_neg] using t.sub a b)

theorem stable : InvariantUnder H t.blind := by
  intro g x h
  change t.rel (g • x) 0
  simpa using t.equiv g h

def transfer (d : Carrier R D) : Section H W X where
  rel := fun a y => ∃ x ∈ D, t.rel x a ∧ R.rel x y
  zero := ⟨0,D.zero_mem,t.zero,R.zero⟩
  sub := by
    rintro _ _ _ _ ⟨x,hx,r,z⟩ ⟨y,hy,s,k⟩
    exact ⟨_,D.sub_mem hx hy,t.sub r s,R.sub z k⟩
  equiv := by
    rintro g _ _ ⟨x,hx,r,z⟩
    exact ⟨_,d.inv g _ hx,t.equiv g r,R.equiv g z⟩
  unique := by
    rintro a y z ⟨x,hx,r,b⟩ ⟨w,hw,s,k⟩
    have m : x-w ∈ t.blind := by
      change t.rel (x-w) 0
      simpa using t.sub r s
    exact sub_eq_zero.mp (R.unique (R.sub b k) (d.detect t.stable t.sees ⟨D.sub_mem hx hw,m⟩))
  onto := by
    intro y
    obtain ⟨x,hx,e⟩ := d.full y
    obtain ⟨a,h⟩ := t.total _ hx
    exact ⟨a,x,hx,h,e⟩

include t in
theorem capture (d : Carrier R D) : In H B X := by
  refine ⟨t.transfer d,?_⟩
  rintro _ ⟨_,_,_,h,_⟩
  exact t.lands h

end Reading

end QIso.Detector

