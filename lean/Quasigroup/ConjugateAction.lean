import Quasigroup.ShearSupport
import Quasigroup.Rectangular

/-! The conjugation action on all additive endomorphisms induced
by the given representation. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.BlockTest
open Gluing Patch
universe u v w d
variable {G : Type u} [Group G] {V : Type v} [AddCommGroup V] [DistribMulAction G V]
    {g h : G}

variable (V)

def rep : G →* (AddMonoid.End V)ˣ where
  toFun g := {
    val := linear V g
    inv := linear V g⁻¹
    val_inv := DFunLike.ext _ _ (fun v => smul_inv_smul g v)
    inv_val := DFunLike.ext _ _ (fun v => inv_smul_smul g v) }
  map_one' := Units.ext (DFunLike.ext _ _ (fun v => one_smul G v))
  map_mul' g h := Units.ext (DFunLike.ext _ _ (fun v => mul_smul g h v))

theorem rep_apply (g : G) (x : V) : (rep V g).val x = g • x := rfl

def adjoint : DistribMulAction G (AddMonoid.End V) where
  smul g m := Tensor.twist (rep V g) m
  one_smul m := by
    change Tensor.twist (rep V (1 : G)) m = m
    rw [map_one,Tensor.twist,inv_one,Units.val_one,one_mul,mul_one]
  mul_smul g h m := by
    change Tensor.twist (rep V (g*h)) m = Tensor.twist (rep V g) (Tensor.twist (rep V h) m)
    simp only [map_mul,Tensor.twist,mul_inv_rev,Units.val_mul,mul_assoc]
  smul_zero g := by
    change Tensor.twist (rep V g) 0 = 0
    rw [Tensor.twist,mul_zero,zero_mul]
  smul_add g m n := by
    change Tensor.twist (rep V g) (m+n) = Tensor.twist (rep V g) m + Tensor.twist (rep V g) n
    rw [Tensor.twist,Tensor.twist,Tensor.twist,mul_add,add_mul]

abbrev adjointSmul : SMul G (AddMonoid.End V) := (adjoint (G := G) V).toSMul

attribute [local instance] adjoint
attribute [local instance 2000] adjointSmul
variable {V}

theorem conjugate_apply (f : AddMonoid.End V) (x : V) :
    (g • f) x = g • f (g⁻¹ • x) := rfl

theorem equal_rep (x : AddMonoid.End V) (hx : x*x = 0)
    (act : ∀ v, g • v = v + x v) : rep V g = Tensor.shear x hx :=
  Units.ext (DFunLike.ext _ _ act)

theorem adjoint_shear {x : AddMonoid.End V} {f : AddMonoid.End V}
    (act : ∀ v, g • v = v + x v) (hx : x*x = 0) :
    g • f = (1+x)*f*(1-x) := by
  change Tensor.twist (rep V g) f = _
  rw [equal_rep x hx act]
  rfl

end QIso.BlockTest
