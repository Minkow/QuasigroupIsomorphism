import Quasigroup.PrincipalTransfer
import Quasigroup.ContraDual
import Quasigroup.TensorAction

/-! Reindex both the group and the coefficient representation.
The maps on duals use the inverse change of coordinates. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.BlockTest
open Gluing Gluing.Patch Tensor
attribute [local instance] contra diagonal
universe u v w t r s d
variable {G : Type u} [Group G] {H : Type v} [Group H]
    {V : Type w} [AddCommGroup V] [DistribMulAction G V]
    {W : Type t} [AddCommGroup W] [DistribMulAction H W]
    {X : Type r} [AddCommGroup X] [DistribMulAction G X]
    {Y : Type s} [AddCommGroup Y] [DistribMulAction H Y]
    {p : ℕ} [Fact p.Prime] {σ : H ≃* G}

structure Change (σ : H ≃* G) (V W : Type*) [AddCommGroup V] [AddCommGroup W]
    [DistribMulAction G V] [DistribMulAction H W] where
  e : V ≃+ W
  law : ∀ h : H, ∀ v : V, e (σ h • v) = h • e v

namespace Change
variable (T : Change σ V W)

def transport (P : Patch G V) : Patch H W :=
  fromFunction (fun h => T.e (P.error (σ h))) (by
    intro a b
    dsimp only
    rw [map_mul,P.cocycle,map_add,T.law])

theorem value (P : Patch G V) (h : H) :
    (T.transport P).error h = T.e (P.error (σ h)) := fromFunction_value _ _ _

include T in
theorem pull (h : HOneZero H W) : HOneZero G V := by
  intro P
  obtain ⟨z,t⟩ := h (T.transport P)
  refine ⟨T.e.symm z,fun g => ?_⟩
  obtain ⟨a,rfl⟩ := σ.surjective g
  apply T.e.injective
  rw [map_sub,T.law,T.e.apply_symm_apply,←T.value,t]

def dual (p : ℕ) : Change σ (Covector p V) (Covector p W) where
  e := {
    toFun := fun f => f.comp T.e.symm.toAddMonoidHom
    invFun := fun f => f.comp T.e.toAddMonoidHom
    left_inv := fun f => DFunLike.ext _ _ (fun v => congrArg f (T.e.symm_apply_apply v))
    right_inv := fun f => DFunLike.ext _ _ (fun v => congrArg f (T.e.apply_symm_apply v))
    map_add' := fun _ _ => rfl }
  law := by
    intro h f
    apply DFunLike.ext
    intro w
    change f ((σ h)⁻¹ • T.e.symm w) = f (T.e.symm (h⁻¹ • w))
    apply congrArg f
    apply T.e.injective
    rw [←map_inv,T.law,T.e.apply_symm_apply,T.e.apply_symm_apply]



def linearEquiv (p : ℕ) [Module (ZMod p) V] [Module (ZMod p) W] : V ≃ₗ[ZMod p] W where
  __ := T.e
  map_smul' := ZMod.map_smul T.e

def tensor (p : ℕ) [Module (ZMod p) V] [Module (ZMod p) W] [Module (ZMod p) X]
    [Module (ZMod p) Y] (U : Change σ X Y) : Change σ (V ⊗[ZMod p] X) (W ⊗[ZMod p] Y) where
  e := (TensorProduct.congr (T.linearEquiv p) (U.linearEquiv p)).toAddEquiv
  law := by
    intro h z
    induction z using TensorProduct.induction_on with
    | zero => rw [smul_zero,map_zero,smul_zero]
    | add x y hx hy => rw [smul_add,map_add,hx,hy,map_add,smul_add]
    | tmul x y =>
      rw [Tensor.pure]
      change TensorProduct.congr (T.linearEquiv p) (U.linearEquiv p)
        ((σ h • x) ⊗ₜ[ZMod p] (σ h • y)) =
          h • TensorProduct.congr (T.linearEquiv p) (U.linearEquiv p) (x ⊗ₜ[ZMod p] y)
      rw [TensorProduct.congr_tmul,TensorProduct.congr_tmul,Tensor.pure]
      exact congrArg₂ (fun v w => v ⊗ₜ[ZMod p] w) (T.law h x) (U.law h y)

end Change
end QIso.BlockTest
