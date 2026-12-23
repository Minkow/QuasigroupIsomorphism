import Quasigroup.Axis

/-! The involution on scalars is derived from the matrix involution.
Only the rank-one column construction is used. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Sesqui
open Module
universe u v w
variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]

namespace Axis
variable [StarRing (End K V)] (D : Axis K V)

def scalar (a : K) := D.l (star (a • (1 : End K V)) D.v)

theorem star_scalar (a : K) : star (a • (1 : End K V)) = D.scalar a • (1 : End K V) := by
  apply D.central
  intro T
  have t := congrArg star (Algebra.commutes a (star T))
  rw [Algebra.algebraMap_eq_smul_one,star_mul,star_mul,star_star] at t
  exact t.symm

theorem double (a : K) : D.scalar (D.scalar a) = a := by
  apply D.scalar_inj
  rw [← D.star_scalar,← D.star_scalar,star_star]

theorem times (a b : K) : D.scalar (a*b) = D.scalar a * D.scalar b := by
  apply D.scalar_inj
  rw [← D.star_scalar,mul_comm a b,mul_smul,
    ← show (b • (1:End K V)) * (a • 1) = b • (a • (1:End K V)) by
      rw [Algebra.smul_mul_assoc,one_mul],star_mul,D.star_scalar,D.star_scalar,
    Algebra.smul_mul_assoc,one_mul,mul_smul]

theorem plus (a b : K) : D.scalar (a+b) = D.scalar a + D.scalar b := by
  apply D.scalar_inj
  rw [← D.star_scalar,add_smul,star_add,D.star_scalar,D.star_scalar,add_smul]

def fieldMap : K ≃+* K where
  toFun := D.scalar
  invFun := D.scalar
  left_inv := D.double
  right_inv := D.double
  map_mul' := D.times
  map_add' := D.plus

theorem involutive (a : K) : D.fieldMap (D.fieldMap a) = a := D.double a

theorem scaled (a : K) (T : End K V) : star (a • T) = D.fieldMap a • star T := by
  have h : a • T = T * (a • (1 : End K V)) := by
    ext x
    rw [LinearMap.smul_apply,End.mul_apply,LinearMap.smul_apply,End.one_apply,map_smul]
  rw [h,star_mul,D.star_scalar,Algebra.smul_mul_assoc,one_mul]
  rfl

end Axis
end QIso.Sesqui
