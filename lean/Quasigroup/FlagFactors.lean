import Quasigroup.InducedFlag

/-! Realize a section between two consecutive spaces by their
actual quotient. The quotient action is the one used by the
affine solver. -/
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

variable {D E : AddSubgroup X} (h : InvariantUnder G D) (k : InvariantUnder G E)

def subAction : DistribMulAction G D where
  smul g x := ⟨g • x.val,h _ _ x.property⟩
  one_smul x := Subtype.ext (one_smul G x.val)
  mul_smul a b x := Subtype.ext (mul_smul a b x.val)
  smul_zero g := Subtype.ext (smul_zero g)
  smul_add g x y := Subtype.ext (smul_add g x.val y.val)

def subspace : letI := subAction h; Section G X D := by
  letI := subAction h
  exact {
    rel := fun x y => x = y.val
    zero := rfl
    sub := fun a b => congrArg₂ (· - ·) a b
    equiv := fun g _ _ a => congrArg (g • ·) a
    unique := fun a b => Subtype.ext (a.symm.trans b)
    onto := fun _ => ⟨_,rfl⟩ }

def quotient (P : Patch G X) : letI := (P.bySpace h).act; Section G X (X ⧸ D) := by
  letI := (P.bySpace h).act
  refine {
    rel := fun x y => (QuotientAddGroup.mk' D) x = y
    zero := map_zero _
    sub := ?_
    equiv := ?_
    unique := fun a b => a.symm.trans b
    onto := QuotientAddGroup.mk'_surjective D }
  · rintro _ _ _ _ rfl rfl
    exact map_sub _ _ _
  rintro g x _ rfl
  exact ((P.bySpace h).project g x).symm

theorem quotient_full (P : Patch G X) : letI := (P.bySpace h).act
    (quotient h P).domain = ⊤ := by
  letI := (P.bySpace h).act
  ext x
  exact iff_of_true ⟨_,rfl⟩ (AddSubgroup.mem_top _)

theorem quotient_kernel (P : Patch G X) : letI := (P.bySpace h).act
    (quotient h P).kernel = D := by
  letI := (P.bySpace h).act
  ext x
  exact QuotientAddGroup.eq_zero_iff x

abbrev Layer (D E : AddSubgroup X) := ↥E ⧸ D.comap E.subtype

def neutral (G X : Type*) [Group G] [AddCommGroup X] [DistribMulAction G X] : Patch G X :=
  Patch.fromFunction (fun _ => 0) (by intros; rw [smul_zero,zero_add])

include h in
theorem inside : letI := subAction k
    InvariantUnder G (D.comap E.subtype) := by
  letI := subAction k
  intro g x hx
  exact h g _ hx

def layerAct : DistribMulAction G (Layer D E) :=
  letI := subAction k
  ((neutral G E).bySpace (inside h k)).act

def layer : letI := layerAct h k; Section G X (Layer D E) :=
  letI := subAction k
  letI := layerAct h k
  (subspace k).trans (quotient (inside h k) (neutral G E))

theorem domain_eq : letI := layerAct h k
    (layer h k).domain = E := by
  letI := layerAct h k
  ext x
  constructor
  · rintro ⟨_,y,rfl,_⟩
    exact y.property
  intro hx
  exact ⟨_,⟨x,hx⟩,rfl,rfl⟩

theorem kernel_eq (le : D ≤ E) : letI := layerAct h k
    (layer h k).kernel = D := by
  letI := layerAct h k
  ext x
  constructor
  · rintro ⟨y,rfl,t⟩
    exact (QuotientAddGroup.eq_zero_iff (N := D.comap E.subtype) y).mp t
  intro hx
  exact ⟨⟨x,le hx⟩,rfl,(QuotientAddGroup.eq_zero_iff (N := D.comap E.subtype) ⟨x,le hx⟩).mpr hx⟩

def pass (R : Section G X Y) (le : D ≤ E) :
    letI := layerAct h k
    letI := layerAct (R.image_stable h) (R.image_stable k)
    Section G (Layer D E) (Layer (R.image D) (R.image E)) := by
  letI := layerAct h k
  letI := layerAct (R.image_stable h) (R.image_stable k)
  refine R.induced (layer h k) (layer (R.image_stable h) (R.image_stable k)) ?_ ?_
  · rw [kernel_eq h k le,kernel_eq _ _ (R.image_mono le)]
  rw [domain_eq,domain_eq]

end Section
end QIso.Tensor
