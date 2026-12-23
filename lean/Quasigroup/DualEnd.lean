import Quasigroup.CrossedFilter
import Quasigroup.ContraDual
import Quasigroup.ConjugateAction
import Mathlib.LinearAlgebra.Contraction

/-! Over the prime field the mixed tensor of a dual and a
natural space is exactly the additive endomorphism space with
its conjugation action. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.BlockTest
open Gluing Tensor
attribute [local instance] contra diagonal adjoint
attribute [local instance 2000] adjointSmul
universe u v w d
variable {p : ℕ} [Fact p.Prime] {G : Type u} [Group G]
    {V : Type v} [AddCommGroup V] [Module (ZMod p) V]
    {W : Type w} [AddCommGroup W] [Module (ZMod p) W]

def linearize (p : ℕ) (V W : Type*) [AddCommGroup V] [AddCommGroup W]
    [Module (ZMod p) V] [Module (ZMod p) W] :
    (V →+ W) ≃ₗ[ZMod p] (V →ₗ[ZMod p] W) where
  __ := AddMonoidHom.toZModLinearMapEquiv p
  map_smul' := ZMod.map_smul (AddMonoidHom.toZModLinearMapEquiv p)

theorem finite_homs (V W : Type*) [AddCommGroup V] [AddCommGroup W] [Finite V] [Finite W] :
    Finite (V →+ W) :=
  Finite.of_injective (fun f : V →+ W => (f : V → W)) (fun _ _ h => DFunLike.ext _ _ (congrFun h))

variable [FiniteDimensional (ZMod p) V]

def contraction (p : ℕ) [Fact p.Prime] (V : Type*) [AddCommGroup V] [Module (ZMod p) V]
    [FiniteDimensional (ZMod p) V] :
    (Covector p V ⊗[ZMod p] V) ≃+ AddMonoid.End V :=
  ((TensorProduct.congr (linearize p V (ZMod p)) (.refl (ZMod p) V)).trans
    (dualTensorHomEquiv (ZMod p) V V)).toAddEquiv.trans (AddMonoidHom.toZModLinearMapEquiv p).symm

theorem contract_pure (f : Covector p V) (x y : V) :
    contraction p V (f ⊗ₜ[ZMod p] x) y = f y • x := rfl

variable [DistribMulAction G V]

theorem contract_act (g : G) (z : Covector p V ⊗[ZMod p] V) :
    contraction p V (g • z) = g • (contraction p V z) := by
  induction z using TensorProduct.induction_on with
  | zero =>
    change contraction p V (g • (0 : Covector p V ⊗[ZMod p] V)) = _
    rw [smul_zero,map_zero]
    apply DFunLike.ext
    intro x
    rw [conjugate_apply,AddMonoidHom.zero_apply,AddMonoidHom.zero_apply,smul_zero]
  | add x y hx hy =>
    rw [smul_add,map_add,hx,hy,map_add]
    apply DFunLike.ext
    intro z
    rw [AddMonoidHom.add_apply,conjugate_apply,conjugate_apply,conjugate_apply,
      AddMonoidHom.add_apply,smul_add]
  | tmul f x =>
    rw [Tensor.pure]
    apply DFunLike.ext
    intro y
    rw [conjugate_apply,contract_pure,contract_pure,contra_apply]
    exact (ZMod.map_smul (Patch.linear V g) _ _).symm

theorem contract_filter (a b : Shape) (s t : G) (z : Covector p V ⊗[ZMod p] V) :
    project a s _ (project b t _ (contraction p V z)) =
      contraction p V (pairs a b s t _ _ p z) := by
  let e : (Covector p V ⊗[ZMod p] V) →+ AddMonoid.End V := (contraction p V).toAddMonoidHom
  have c (a : Shape) (g : G) (x : Covector p V ⊗[ZMod p] V) :
      project a g _ (contraction p V x) = contraction p V (project a g _ x) :=
    by
      have eq (n : ℕ) : e (g^n • x) = g^n • e x := contract_act (g^n) x
      exact (pass a (s := g) (x := x) e eq).symm
  rw [c,c]
  rfl

end QIso.BlockTest
