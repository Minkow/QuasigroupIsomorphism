import Quasigroup.FactorCoordinates

/-! Each off-diagonal block is a dual tensor. Writing a whole
row as a sum of such blocks gives a surjective parameterization
of its possible errors. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.FlagLift
open Gluing Gluing.Patch Tensor BlockTest
universe u v w t d i
variable {G : Type u} [Group G] {p : ℕ} [Fact p.Prime]
    {V : Type v} [AddCommGroup V] [DistribMulAction G V]
    {W : Type w} [AddCommGroup W] [DistribMulAction G W]

attribute [local instance] contra diagonal

structure Row (G V W M : Type*) [Group G] [AddCommGroup V] [AddCommGroup W] [AddCommGroup M]
    [DistribMulAction G V] [DistribMulAction G W] [DistribMulAction G M] where
  eval : M →+ (V →+ W)
  onto : Function.Surjective eval
  acts : ∀ (g : G) x v, eval (g • x) (g • v) = g • eval x v

variable [Module (ZMod p) V] [Module (ZMod p) W] [Finite V]

def contract (p : ℕ) [Fact p.Prime] (V W : Type*) [AddCommGroup V] [Module (ZMod p) V]
    [Finite V] [AddCommGroup W] [Module (ZMod p) W] :
    (Covector p V ⊗[ZMod p] W) ≃+ (V →+ W) := by
  letI : Module.Finite (ZMod p) V := Module.Finite.of_finite
  exact ((TensorProduct.congr (linearize p V (ZMod p)) (.refl (ZMod p) W)).trans
    (dualTensorHomEquiv (ZMod p) V W)).toAddEquiv.trans (AddMonoidHom.toZModLinearMapEquiv p).symm

theorem pure_eval (f : Covector p V) (x : W) (y : V) :
    contract p V W (f ⊗ₜ[ZMod p] x) y = f y • x := rfl

theorem diagonal_eval (g : G) (x : Covector p V ⊗[ZMod p] W) (v : V) :
    contract p V W (g • x) (g • v) = g • contract p V W x v := by
  induction x using TensorProduct.induction_on with
  | zero => rw [smul_zero,map_zero,AddMonoidHom.zero_apply,AddMonoidHom.zero_apply,smul_zero]
  | add x y a b =>
    rw [smul_add,map_add,map_add,AddMonoidHom.add_apply,AddMonoidHom.add_apply,a,b,smul_add]
  | tmul f w =>
    rw [Tensor.pure,pure_eval,contra_apply,inv_smul_smul,pure_eval]
    exact (ZMod.map_smul (linear W g) _ _).symm

variable {J : Type i} [Fintype J] {A : J → Type t}
  [∀ j, AddCommGroup (A j)] [∀ j, Module (ZMod p) (A j)] [∀ j, Finite (A j)]
  [∀ j, DistribMulAction G (A j)]

def assemble (p : ℕ) [Fact p.Prime] (A : J → Type t) [∀ j, AddCommGroup (A j)]
    [∀ j, Module (ZMod p) (A j)] [∀ j, Finite (A j)]
    (W : Type w) [AddCommGroup W] [Module (ZMod p) W] :
    (∀ j, Covector p (A j) ⊗[ZMod p] W) →+ ((∀ j, A j) →+ W) :=
  AddMonoidHom.mk' (fun z => AddMonoidHom.mk'
    (fun v => ∑ j, contract p (A j) W (z j) (v j)) (by
      intro x y
      simp only [Pi.add_apply,map_add,Finset.sum_add_distrib])) (by
        intro a b
        apply DFunLike.ext
        intro x
        simp only [AddMonoidHom.mk'_apply,Pi.add_apply,map_add,Finset.sum_add_distrib,
          AddMonoidHom.add_apply])

def fullRow (p : ℕ) [Fact p.Prime] (G : Type u) [Group G]
    (A : J → Type t) [∀ j, AddCommGroup (A j)] [∀ j, Module (ZMod p) (A j)]
    [∀ j, Finite (A j)] [∀ j, DistribMulAction G (A j)]
    (W : Type w) [AddCommGroup W] [Module (ZMod p) W] [DistribMulAction G W] :
    Row G (∀ j, A j) W (∀ j, Covector p (A j) ⊗[ZMod p] W) where
  eval := assemble p A W
  onto := by
    intro f
    let g (j : J) := f.comp (AddMonoidHom.single A j)
    refine ⟨fun j => (contract p (A j) W).symm (g j),?_⟩
    apply DFunLike.ext
    intro x
    change (∑ j, contract p (A j) W ((contract p (A j) W).symm (g j)) (x j)) = f x
    simp only [AddEquiv.apply_symm_apply]
    change (∑ j, f (Pi.single j (x j))) = f x
    rw [←map_sum,Finset.univ_sum_single]
  acts := by
    intro g z v
    change (∑ j, contract p (A j) W (g • z j) (g • v j)) =
      g • ∑ j, contract p (A j) W (z j) (v j)
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl (fun j _ => diagonal_eval _ _ _)

end QIso.FlagLift
