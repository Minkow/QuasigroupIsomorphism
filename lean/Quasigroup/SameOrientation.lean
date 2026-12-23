import Quasigroup.RotationFamily
import Quasigroup.AxisDual

/-! The two identical orientations, and the degree-one modules,
also for every invariant subquotient. -/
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

attribute [local instance] contra Tensor.diagonal adjoint
attribute [local instance 2000] adjointSmul
open scoped TensorProduct

variable {p : ℕ} [Fact p.Prime]
namespace Rotations
variable (F : Rotations p K B G) (R : Roots K B G)



omit [Fact p.Prime] in
theorem nat_drop (i j : I) (x : Blocks B) : F.test i j (Blocks B) x = 0 := by
  change project _ _ _ (project _ _ _ x) = _
  rw [(F.axis j).natural_inv,map_zero]

theorem dual_drop (i j : I) (x : Covector p (Blocks B)) :
    F.test i j (Covector p (Blocks B)) x = 0 := (F.axis i).dual _

include R
variable [∀ i, Module (ZMod p) (B i)]
theorem tensor_drop (i j : I) (h : i ≠ j) (z : Blocks B ⊗[ZMod p] Blocks B) :
    F.test i j _ z = 0 := by
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero]
  | add x y hx hy => rw [map_add,hx,hy,add_zero]
  | tmul x y =>
    let S := F.axis i
    let T := F.axis j
    change pairs _ _ _ _ _ _ _ _ = _
    rw [crossed (F.commute R i j).inv_right (S.disjoint T h) (S.disjoint T h),
      T.natural_inv,T.natural_inv,TensorProduct.tmul_zero,TensorProduct.zero_tmul,zero_add]

omit [∀ i, Module (ZMod p) (B i)] in
theorem cotensor_drop (i j : I) (h : i ≠ j)
    (z : Covector p (Blocks B) ⊗[ZMod p] Covector p (Blocks B)) :
    F.test i j _ z = 0 := by
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero]
  | add x y hx hy => rw [map_add,hx,hy,add_zero]
  | tmul x y =>
    let S := F.axis i
    let T := F.axis j
    change pairs _ _ _ _ _ _ _ _ = _
    rw [crossed (F.commute R i j).inv_right (S.dual_disjoint T h p) (S.dual_disjoint T h p),
      S.dual,S.dual,TensorProduct.tmul_zero,TensorProduct.zero_tmul,zero_add]

end Rotations
end QIso.BlockTest
