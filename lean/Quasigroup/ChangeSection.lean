import Quasigroup.ChangeGroup

/-! Transport vanishing for all subquotients. On the target,
only the domain of the action changes. -/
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

def AllSections (p : ℕ) (G : Type u) (V : Type w) [Group G]
    [AddCommGroup V] [DistribMulAction G V] :=
  ∀ {M : Type d} [AddCommGroup M] [Module (ZMod p) M] [Finite M] [DistribMulAction G M],
    Section G V M → HOneZero G M

namespace Change
variable (T : Change σ V W)

def sectionOf (D : Section G V X) : letI := DistribMulAction.compHom X σ.toMonoidHom
    Section H W X := by
  letI := DistribMulAction.compHom X σ.toMonoidHom
  refine ⟨fun w x => D.rel (T.e.symm w) x,?_,?_,?_,?_,?_⟩
  · dsimp only
    rw [map_zero]
    exact D.zero
  · intro w x a b hw ha
    rw [map_sub]
    exact D.sub hw ha
  · intro h w x e
    have k : T.e.symm (h • w) = σ h • T.e.symm w := by
      apply T.e.injective
      rw [T.law,T.e.apply_symm_apply,T.e.apply_symm_apply]
    rw [k]
    exact D.equiv _ e
  · exact fun e k => D.unique e k
  intro x
  obtain ⟨y,hy⟩ := D.onto x
  exact ⟨T.e y,by dsimp only; rw [T.e.symm_apply_apply]; exact hy⟩

include T in
omit [Fact p.Prime] in
theorem sections (h : AllSections.{v,t,d} p H W) : AllSections.{u,w,d} p G V := by
  intro M _ _ _ _ D
  letI := DistribMulAction.compHom M σ.toMonoidHom
  let U : Change σ M M := ⟨.refl _,fun _ _ => rfl⟩
  exact U.pull (h (T.sectionOf D))

end Change
end QIso.BlockTest
