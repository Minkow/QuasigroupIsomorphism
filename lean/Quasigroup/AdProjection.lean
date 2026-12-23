import Quasigroup.DualEnd
import Quasigroup.AxisDual

/-! On the mixed tensor the product of the two block filters
is precisely one rectangular corner, in all characteristics. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.BlockTest
open Gluing Module
universe u v w d
variable {I : Type v} {B : I → Type w} [∀ i, AddCommGroup (B i)]
  {i j k l : I}

open Gluing.Patch
variable {K : Type d} [Field K] [∀ i, Module K (B i)] {G : Type u} [Group G]
    [DistribMulAction G (Blocks B)]

variable {a b : Shape} {s t : G}

attribute [local instance] contra Tensor.diagonal adjoint
attribute [local instance 2000] adjointSmul
open scoped TensorProduct

variable {p : ℕ} [Fact p.Prime] [∀ i, Module (ZMod p) (B i)]
namespace Axis
variable (S : Axis K B i a s) (T : Axis K B j b t) (R : Roots K B G) (h : i ≠ j)

include S T R h

theorem contract_pair (f : Covector p (Blocks B)) (x : Blocks B) :
    pairs a b s t⁻¹ _ _ p (f ⊗ₜ[ZMod p] x) =
      (f.comp (coordinate B j)) ⊗ₜ[ZMod p] (coordinate B i x) := by
  rw [crossed (S.commutes R h T).inv_right (S.dual_disjoint T h p) (S.disjoint T h),
    S.dual,TensorProduct.zero_tmul,zero_add,T.dual_inv,S.natural]
  rfl

variable [fd : FiniteDimensional (ZMod p) (Blocks B)]
include fd

theorem corner_formula (z : Covector p (Blocks B) ⊗[ZMod p] Blocks B) :
    contraction p (Blocks B) (pairs a b s t⁻¹ _ _ p z) =
      corner i j (extract i j (contraction p (Blocks B) z)) := by
  induction z using TensorProduct.induction_on with
  | zero =>
    rw [map_zero,map_zero]
    exact (corner_zero _ _).symm
  | add x y hx hy =>
    rw [map_add,map_add,hx,hy,map_add,← corner_add]
    rfl
  | tmul f x =>
    rw [S.contract_pair T R h]
    apply DFunLike.ext
    intro y
    rw [contract_pure]
    change f (coordinate B j y) • coordinate B i x =
      coordinate B i (contraction p (Blocks B) (f ⊗ₜ[ZMod p] x) (coordinate B j y))
    rw [contract_pure,ZMod.map_smul]

theorem adjoint_projection (F : Maps B) :
    project a s (Maps B) (project b t⁻¹ (Maps B) F) = corner i j (extract i j F) := by
  obtain ⟨z,rfl⟩ := (contraction p (Blocks B)).surjective F
  rw [contract_filter,S.corner_formula T R h]

end Axis
end QIso.BlockTest
