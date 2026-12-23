import Quasigroup.SLProduct

/-! Dualizing a slot preserves the allowed types. All pairings
here are over the prime field. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.BlockTest
open Gluing Gluing.Patch Matrix Standard Tensor
attribute [local instance] contra naturalAction Tensor.diagonal
universe u v w t d i
variable {p : ℕ} [Fact p.Prime] {K : Type u} [Field K]
    {N : Type v} [Fintype N] [DecidableEq N]
    {V : Type w} [AddCommGroup V] [DistribMulAction (SpecialLinearGroup N K) V]
    {W : Type t} [AddCommGroup W] [DistribMulAction (SpecialLinearGroup N K) W]

def bidual (p : ℕ) [Fact p.Prime] (A : Type*) [AddCommGroup A] [Module (ZMod p) A] [Finite A] :
    A ≃+ Covector p (Covector p A) := by
  letI : Module.Finite (ZMod p) A := Module.Finite.of_finite
  exact ((Module.evalEquiv (ZMod p) A).trans
    (linearize p A (ZMod p)).dualMap).toAddEquiv.trans (AddMonoidHom.toZModLinearMapEquiv p).symm

theorem bidual_eq {A : Type*} [AddCommGroup A] [Module (ZMod p) A] [Finite A]
    (x : A) (f : Covector p A) : bidual p A x f = f x := rfl

theorem bidual_act {G : Type*} [Group G] {A : Type*} [AddCommGroup A] [Module (ZMod p) A]
    [Finite A] [DistribMulAction G A] (g : G) (x : A) :
    bidual p A (g • x) = g • bidual p A x := by
  apply DFunLike.ext
  intro f
  rw [bidual_eq,contra_apply,bidual_eq,contra_apply,inv_inv]

theorem LinearType.dual [Finite K] [CharP K p] (T : LinearType p K N V) :
    LinearType p K N (Covector p V) := by
  rcases T with fix|A|A
  · left
    intro g f
    exact DFunLike.ext _ _ (fun v => by rw [contra_apply,fix])
  · exact .inr (.inr ⟨(Classical.choice A).dual p⟩)
  letI := primeSpace p K K
  let B := (Classical.choice A).dual p
  let e := bidual p (N → K)
  refine .inr (.inl ⟨⟨B.e.trans e.symm,?_⟩⟩)
  intro g f
  rw [AddEquiv.trans_apply,B.law,AddEquiv.trans_apply]
  apply e.injective
  unfold e
  rw [bidual_act,AddEquiv.apply_symm_apply,AddEquiv.apply_symm_apply]

theorem comp_contra {G H : Type*} [Group G] [Group H] (p : ℕ)
    (A : Type*) [AddCommGroup A] [DistribMulAction G A] (σ : H →* G) :
    DistribMulAction.compHom (Covector p A) σ =
      @contra H _ p A _ (DistribMulAction.compHom A σ) := by
  apply DistribMulAction.ext
  funext g f
  apply DFunLike.ext
  intro x
  change f ((σ g)⁻¹ • x) = f (σ (g⁻¹) • x)
  rw [map_inv]

namespace Factors
variable {F : Factors.{i,u,v} p} {A : Type w} [AddCommGroup A] [DistribMulAction F.group A]

theorem Slot.dual (h : F.Slot A) : F.Slot (Covector p A) := by
  intro j
  letI := DistribMulAction.compHom A (F.inject j)
  rw [comp_contra]
  exact LinearType.dual (V := A) (h j)

end Factors
end QIso.BlockTest
