import Quasigroup.PrimeBridgeAction

/-! A permuted direct sum in the module gives a block system in the original multiplicative group. The same transport respects the homomorphism of block labels. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Factors.PrimeBridge
open Subgroup Tensor Tensor.Problem NaturalAction CyclicScan Gluing Clifford Moving
universe u v w
variable {E : Type u} [CommGroup E] [Finite E] {H : Subgroup (MulAut E)}
    {p : ℕ} [Fact p.Prime]
set_option synthInstance.maxHeartbeats 125000
set_option maxHeartbeats 650000

attribute [local instance] rep
variable [Module (ZMod p) (Additive E)]

variable {I U : Type u} [Fintype I] [Nontrivial I] [AddCommGroup U] [Nontrivial U]
  [Module (ZMod p) U] [FiniteDimensional (ZMod p) U]
  (b : Additive E ≃ₗ[ZMod p] (I → U))

def blockMap : E ≃* (I → Multiplicative U) where
  toFun x i := Multiplicative.ofAdd (b (Additive.ofMul x) i)
  invFun f := (b.symm fun i => (f i).toAdd).toMul
  left_inv x := congrArg Additive.toMul (b.symm_apply_apply (Additive.ofMul x))
  right_inv f := by
    change (fun i => Multiplicative.ofAdd (b (b.symm fun i => (f i).toAdd) i)) = f
    rw [b.apply_symm_apply]
    rfl
  map_mul' x y := funext fun i => congrArg Multiplicative.ofAdd
    (congrFun (b.map_add (Additive.ofMul x) (Additive.ofMul y)) i)

def blocks (H : Subgroup (MulAut E)) (h : Permutes b (⊤ : Subgroup H)) : DirectBlocks H where
  I := I
  V _ := Multiplicative U
  finite _ := by
    haveI : Finite U := Module.finite_of_finite (ZMod p)
    infer_instance
  rep := blockMap b
  perm := Finest.action b h
  tracks g i x y e := congrArg Multiplicative.ofAdd
    (Finest.carries b h g i (x := Additive.ofMul x) (y := Additive.ofMul y)
      (congrArg Multiplicative.toAdd e))

theorem primitive (empty : IsEmpty (DirectBlocks H)) :
    Primitive (plain p H (Additive E) (Additive E)) := by
  intro I U _ _ _ _ _ _ b h
  exact empty.false (blocks (E := E) (p := p) b H h)

end QIso.Factors.PrimeBridge

