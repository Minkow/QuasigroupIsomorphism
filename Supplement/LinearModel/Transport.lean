import Supplement.LinearModel.Natural
import Supplement.SmallBase

/-!
# Transport to the field of definition

The given density hypothesis makes each transported K-scalar a
D-scalar. This one direction suffices. Every D-linear automorphism
pulls back to a K-linear automorphism, so every commutator of two
such automorphisms pulls back to a determinant-one matrix.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.LinearModel
open _root_.Matrix (SpecialLinearGroup)
open Subgroup Module Moving
attribute [local instance] BlockTest.Standard.naturalAction
universe v
variable {K G D V : Type v} [Field K] [Group G] [Field D] [AddCommGroup V] [Module D V]
  {N : Type} [Fintype N] [DecidableEq N] {ρ : G →* AddAut V}
  {e : SpecialLinearGroup N K ≃* G} {F : (N → K) ≃+ V}

def linear (ρ : G →* AddAut V) (lin : ∀ g (c : D) x, ρ g (c • x) = c • ρ g x) :
    G →* (V ≃ₗ[D] V) where
  toFun g := { ρ g with map_smul' := lin g }
  map_one' := LinearEquiv.ext (fun x => by change ρ 1 x = x; rw [map_one]; rfl)
  map_mul' g h := LinearEquiv.ext (fun x => by
    change ρ (g*h) x = ρ g (ρ h x)
    rw [map_mul]; rfl)

def Scalars (D : Type v) [Field D] [Module D V] (F : (N → K) ≃+ V) : Prop :=
  ∀ c : K, ∃ b : D, ∀ x, F (c • x) = b • F x

theorem scalars [Nontrivial V] (d : Dense ρ D) (t : ∀ g w, F (g • w) = ρ (e g) (F w)) :
    Scalars D F := by
  intro c
  let a := F.toAddMonoidHom.comp ((c • AddMonoidHom.id (N → K)).comp F.symm.toAddMonoidHom)
  have m (g : G) (y : V) : a (ρ g y) = ρ g (a y) := by
    obtain ⟨r,rfl⟩ := e.surjective g
    obtain ⟨x,rfl⟩ := F.surjective y
    change F (c • F.symm (ρ (e r) (F x))) = ρ (e r) (F (c • F.symm (F x)))
    rw [←t,F.symm_apply_apply,F.symm_apply_apply,←Special.scale,t]
  obtain ⟨b,w⟩ := Implementer.scalar d a m
  refine ⟨b,fun x => ?_⟩
  have s := w (F x)
  change F (c • F.symm (F x)) = _ at s
  rwa [F.symm_apply_apply] at s

def pull (h : Scalars D F) : (V ≃ₗ[D] V) →* ((N → K) ≃ₗ[K] (N → K)) where
  toFun f := {
    __ := (F.trans f.toAddEquiv).trans F.symm
    map_smul' := by
      intro c w
      obtain ⟨b,t⟩ := h c
      apply F.injective
      change F (F.symm (f (F (c • w)))) = F (c • (F.symm (f (F w))))
      rw [F.apply_symm_apply,t,t,F.apply_symm_apply,map_smul] }
  map_one' := by
    apply LinearEquiv.ext
    exact fun w => F.symm_apply_apply w
  map_mul' a b := by
    apply LinearEquiv.ext
    intro w
    change F.symm (a (b (F w))) = F.symm (a (F (F.symm (b (F w)))))
    rw [F.apply_symm_apply]

theorem image [Nontrivial V] (q : Quasi G) (d : Dense ρ D)
    (lin : ∀ g (c : D) x, ρ g (c • x) = c • ρ g x)
    (t : ∀ g w, F (g • w) = ρ (e g) (F w)) :
    (linear ρ lin).range = ⁅(⊤ : Subgroup (V ≃ₗ[D] V)),⊤⁆ := by
  apply le_antisymm ((perfect_range (linear ρ lin) q.perfect).symm.le.trans
    (commutator_mono le_top le_top))
  apply commutator_le.mpr
  intro a _ b _
  let P := pull (scalars d t)
  let f := P ⁅a,b⁆
  have u : LinearEquiv.det f = 1 := by
    unfold f
    rw [map_commutatorElement,map_commutatorElement,
      commutatorElement_eq_one_iff_mul_comm,mul_comm]
  let g : SpecialLinearGroup N K := ⟨LinearMap.toMatrix' f.toLinearMap,by
    rw [LinearMap.det_toMatrix',←LinearEquiv.coe_det,u,Units.val_one]⟩
  refine ⟨e g,LinearEquiv.ext (fun y => ?_)⟩
  obtain ⟨w,rfl⟩ := F.surjective y
  change ρ (e g) (F w) = _
  rw [←t,show g • w = f w from LinearMap.toMatrix'_mulVec _ _]
  exact F.apply_symm_apply _

end QIso.Supplement.LinearModel
