import Quasigroup.TensorStep
import Quasigroup.CoordinateFlag
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-! Inside the kernel of one slot, the tensor is a list of copies
of the other slot. The same orbit bounds survive every subquotient. -/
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

attribute [local instance] diagonal
variable [Fact p.Prime] [FiniteDimensional (ZMod p) X]

def rows (p : ℕ) [Fact p.Prime] (X Y : Type*) [AddCommGroup X] [Module (ZMod p) X]
    [FiniteDimensional (ZMod p) X] [AddCommGroup Y] [Module (ZMod p) Y] :
    X ⊗[ZMod p] Y ≃ₗ[ZMod p] (Fin (finrank (ZMod p) X) → Y) :=
  (TensorProduct.comm _ _ _).trans
    ((TensorProduct.congr (LinearEquiv.refl _ _) (finBasis (ZMod p) X).equivFun).trans
      (TensorProduct.piScalarRight _ _ _ _))

theorem row_pure (x : X) (y : Y) (i : Fin (finrank (ZMod p) X)) :
    rows p X Y (x ⊗ₜ[ZMod p] y) i = (finBasis (ZMod p) X).equivFun x i • y := by
  rw [rows,LinearEquiv.trans_apply,TensorProduct.comm_tmul,LinearEquiv.trans_apply,
    TensorProduct.congr_tmul,TensorProduct.piScalarRight_apply,TensorProduct.piScalarRightHom_tmul]
  rfl

variable (fix : ∀ (g : G) (x : X), g • x = x)
include fix
theorem row_acts (g : G) (v : X ⊗[ZMod p] Y) (i : Fin (finrank (ZMod p) X)) :
    rows p X Y (g • v) i = g • rows p X Y v i := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb =>
    rw [smul_add,map_add,map_add,Pi.add_apply,Pi.add_apply,smul_add,ha,hb]
  | tmul x y =>
    rw [pure,fix,row_pure,row_pure]
    exact (ZMod.map_smul (DistribMulAction.toAddMonoidHom Y g) _ _).symm

variable [Finite Y]

theorem row_chain :
    Stages G (Nat.card Y) (⊥ : AddSubgroup (X ⊗[ZMod p] Y)) ⊤ (finrank (ZMod p) X) := by
  let f := (rows p X Y).toLinearMap.toAddMonoidHom
  have h (s) : InvariantUnder G (CoordinateFlag.cut f s) := by
    intro g x hx i hi
    change rows p X Y (g • x) i = 0
    rw [row_acts fix,show rows p X Y x i = 0 from hx i hi,smul_zero]
  have t := CoordinateFlag.stages f h Finset.univ
  rw [CoordinateFlag.all f (rows p X Y).injective,Finset.card_univ,Fintype.card_fin] at t
  exact t

variable {M : Type s} [AddCommGroup M] [DistribMulAction G M]

def row_program (R : Section G (X ⊗[ZMod p] Y) M) (P : Patch G M) (w : M) :
    P.Program w (finrank (ZMod p) X) (Nat.card Y) :=
  P.program w (R.flag (row_chain fix))

end QIso.Tensor
