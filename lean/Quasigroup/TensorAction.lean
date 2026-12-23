import Quasigroup.ExactPair
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Finiteness

/-! The simultaneous group action on a prime-field tensor product.
Every additive action on the two slots is automatically linear. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Tensor
open Gluing Module
universe u v w t r s
variable {G : Type u} [Group G] {p : ℕ}
  {X : Type v} [AddCommGroup X] [Module (ZMod p) X] [DistribMulAction G X]
  {Y : Type w} [AddCommGroup Y] [Module (ZMod p) Y] [DistribMulAction G Y]
  {Z : Type t} [AddCommGroup Z] [Module (ZMod p) Z] [DistribMulAction G Z]
  {W : Type r} [AddCommGroup W] [Module (ZMod p) W] [DistribMulAction G W]

def operator (p : ℕ) (X : Type v) [AddCommGroup X] [Module (ZMod p) X]
    [DistribMulAction G X] (g : G) : X →ₗ[ZMod p] X :=
  (DistribMulAction.toAddMonoidHom X g).toZModLinearMap p

def diagonal (p : ℕ) (G X Y : Type*) [Group G]
    [AddCommGroup X] [Module (ZMod p) X] [DistribMulAction G X]
    [AddCommGroup Y] [Module (ZMod p) Y] [DistribMulAction G Y] :
    DistribMulAction G (X ⊗[ZMod p] Y) where
  smul g := TensorProduct.map (operator p X g) (operator p Y g)
  smul_add g := map_add _
  smul_zero g := map_zero _
  one_smul z := by
    change TensorProduct.map (operator p X (1:G)) (operator p Y (1:G)) z = z
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero]
    | add a b ha hb => rw [map_add,ha,hb]
    | tmul x y =>
      rw [TensorProduct.map_tmul]
      change ((1:G) • x) ⊗ₜ[ZMod p] ((1:G) • y) = _
      rw [one_smul,one_smul]
  mul_smul a b z := by
    change TensorProduct.map (operator p X (a*b)) (operator p Y (a*b)) z =
      TensorProduct.map (operator p X a) (operator p Y a)
        (TensorProduct.map (operator p X b) (operator p Y b) z)
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero,map_zero,map_zero]
    | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
    | tmul x y =>
      rw [TensorProduct.map_tmul,TensorProduct.map_tmul,TensorProduct.map_tmul]
      change ((a*b) • x) ⊗ₜ[ZMod p] ((a*b) • y) =
        (a • b • x) ⊗ₜ[ZMod p] (a • b • y)
      rw [mul_smul,mul_smul]

attribute [local instance] diagonal

theorem pure (g : G) (x : X) (y : Y) :
    g • (x ⊗ₜ[ZMod p] y) = (g • x) ⊗ₜ[ZMod p] (g • y) :=
  TensorProduct.map_tmul (operator p X g) (operator p Y g) x y

theorem intertwines (f : X →ₗ[ZMod p] Z) (h : ∀ (g : G) x, f (g • x) = g • f x)
    (g : G) (v : X ⊗[ZMod p] Y) :
    f.rTensor Y (g • v) = g • f.rTensor Y v := by
  induction v using TensorProduct.induction_on with
  | zero => rw [smul_zero,map_zero,smul_zero]
  | add x y hx hy => rw [smul_add,map_add,hx,hy,map_add,smul_add]
  | tmul x y => rw [pure,LinearMap.rTensor_tmul,LinearMap.rTensor_tmul,pure,h]

theorem swap_eq (g : G) (v : X ⊗[ZMod p] Y) :
    TensorProduct.comm (ZMod p) X Y (g • v) = g • TensorProduct.comm (ZMod p) X Y v := by
  induction v using TensorProduct.induction_on with
  | zero => rw [smul_zero,map_zero,smul_zero]
  | add x y hx hy => rw [smul_add,map_add,hx,hy,map_add,smul_add]
  | tmul x y => rw [pure,TensorProduct.comm_tmul,TensorProduct.comm_tmul,pure]

def exchange : Section G (Y ⊗[ZMod p] X) (X ⊗[ZMod p] Y) :=
  Section.graphOf (TensorProduct.comm (ZMod p) Y X).toLinearMap.toAddMonoidHom
    (TensorProduct.comm _ _ _).surjective swap_eq

end QIso.Tensor
