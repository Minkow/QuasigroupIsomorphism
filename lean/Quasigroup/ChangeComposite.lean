import Quasigroup.ChangeGroup

/-! Compose and invert changes of coordinates independently of the
choice of prime field. -/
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

namespace Change
variable (T : Change σ V W)

def inverse : Change σ.symm W V where
  e := T.e.symm
  law g w := by
    apply T.e.injective
    rw [T.e.apply_symm_apply,←σ.apply_symm_apply g,T.law,σ.symm_apply_apply,T.e.apply_symm_apply]

def id (G V : Type*) [Group G] [AddCommGroup V] [DistribMulAction G V] :
    Change (MulEquiv.refl G) V V := ⟨AddEquiv.refl _,fun _ _ => rfl⟩

def follow (U : Change (MulEquiv.refl H) W Y) : Change σ V Y where
  e := T.e.trans U.e
  law h v := by
    simp only [AddEquiv.trans_apply,T.law]
    exact U.law h _

end Change

end QIso.BlockTest
