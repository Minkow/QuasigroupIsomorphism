import Quasigroup.CarryMatrix
import Quasigroup.DualEnd
import Quasigroup.TensorFallback

/-! On a joint image, the identity map in the mixed tensor records equality of two possibly different changes of basis. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.MatrixMeet
open Carry BlockTest Tensor Gluing Short Schreier Glue
universe u v w z
variable (B : Axis.{u})

abbrev Pair := AddAut B.V × AddAut B.V
abbrev Form := Covector B.p B.V ⊗[ZMod B.p] B.V

variable (H : Subgroup (Pair B))

def targetAction : DistribMulAction H B.V :=
  DistribMulAction.compHom _ ((MonoidHom.fst _ _).comp H.subtype)

def sourceDual : DistribMulAction H (Covector B.p B.V) :=
  letI : DistribMulAction H B.V := DistribMulAction.compHom _
    ((MonoidHom.snd _ _).comp H.subtype)
  contra (G := H) B.p B.V

attribute [local instance] targetAction sourceDual diagonal

def encode (g : AddAut B.V) : Form B := (contraction B.p B.V).symm g.toAddMonoidHom

theorem eval (g : AddAut B.V) (x : B.V) : contraction B.p B.V (encode B g) x = g x := by
  rw [encode,AddEquiv.apply_symm_apply]
  rfl

theorem contraction_eq (g : H) (t : Form B) (x : B.V) :
    contraction B.p B.V (g • t) x =
      g.val.1 (contraction B.p B.V t (g.val.2⁻¹ x)) := by
  induction t using TensorProduct.induction_on with
  | zero => rw [smul_zero,map_zero,AddMonoidHom.zero_apply,AddMonoidHom.zero_apply,map_zero]
  | add a b ha hb =>
    rw [smul_add,map_add,AddMonoidHom.add_apply,ha,hb,map_add,AddMonoidHom.add_apply,map_add]
  | tmul f y =>
    rw [Tensor.pure,contract_pure,contract_pure]
    exact (ZMod.map_smul g.val.1 (f (g.val.2⁻¹ x)) y).symm

theorem moves (g : H) (w : AddAut B.V) :
    g • encode B 1 = encode B w ↔ g.val.1 * g.val.2⁻¹ = w := by
  rw [← (contraction B.p B.V).injective.eq_iff]
  constructor
  · intro h
    apply AddEquiv.ext
    intro x
    have e := DFunLike.congr_fun h x
    rw [contraction_eq,eval,eval] at e
    exact e
  intro h
  apply DFunLike.ext
  intro x
  rw [contraction_eq,eval,eval]
  exact DFunLike.congr_fun h x

end QIso.MatrixMeet

