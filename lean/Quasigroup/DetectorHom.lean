import Quasigroup.DetectorTable
import Quasigroup.FixedFreeRotation

/-! Pass a marker to any homomorphic image. A putative invariant character downstairs would give one upstairs. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Detector
open Gluing Tensor AxisSteps Moving
universe u v w t i j
variable {G : Type u} [Group G] {H P : Subgroup G} {s : G}
    {V : Type v} [AddCommGroup V] [DistribMulAction G V]
    {X : Type w} [AddCommGroup X] [DistribMulAction H X]
    {A : Type i} [AddCommGroup A] [DistribMulAction H A]
    {R : Section H V X} {D E : AddSubgroup V}
    {p : ℕ} [Fact p.Prime]
attribute [local instance high] both mapsSMul
set_option maxHeartbeats 790000

variable {I : Type j} {J : Type t} {N : I → Space.{u,i} p H} {n : ℕ}

open Subgroup
variable {W : Type w} [Group W] (f : G →* W) (T : Marker p H P s)

include T in
theorem transport_in (a : W) (m : a ∈ P.map f) : f s*a*(f s)⁻¹ ∈ P.map f := by
  obtain ⟨u,k,rfl⟩ := m
  have e := T.twist ⟨u,k⟩
  refine ⟨_,(T.rotate ⟨u,k⟩).property,?_⟩
  rw [←map_inv,←map_mul,←map_mul,e,mul_inv_cancel_right]

def descend : Marker p (H.map f) (P.map f) (f s) := by
  let τ := rotation (f s) (P.map f) (transport_in f T)
  have eq (u : P.map f) : f s*u.val = (τ u).val*f s :=
    (inv_mul_cancel_right (f s*u.val) (f s)).symm
  refine ⟨T.power.map f,τ,eq,?_,?_,?_⟩
  · intro c law fix a
    have l : Homogeneous (c ∘ f.subgroupMap P) := by
      intro x y
      rw [Function.comp_apply,map_mul]
      exact law _ _
    have h (x : P) : (f.subgroupMap P) (T.rotate x) = τ (f.subgroupMap P x) := by
      apply Subtype.ext
      apply mul_right_cancel (b := f s)
      rw [←eq]
      change f (T.rotate x).val*f s = f s*f x.val
      rw [←map_mul,←map_mul,T.twist]
    obtain ⟨_,x,k,rfl⟩ := a
    exact T.mix _ l (by intro u; rw [Function.comp_apply,h,fix]; rfl) ⟨x,k⟩
  · rintro ⟨_,x,k,rfl⟩
    exact (show Commute s x from T.commutes ⟨x,k⟩).map f
  rintro ⟨_,x,k,rfl⟩ ⟨_,u,l,rfl⟩
  obtain ⟨v,e⟩ := T.normalizes ⟨x,k⟩ ⟨u,l⟩
  refine ⟨f.subgroupMap P v,?_⟩
  change f u*f x = f x*f v.val
  rw [←map_mul,←map_mul,e]

end QIso.Detector

