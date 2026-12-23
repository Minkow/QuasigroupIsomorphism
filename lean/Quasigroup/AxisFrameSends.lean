import Quasigroup.AxisFrameMap

/-! The same determinant-one change of coordinates conjugates every element of a framed subgroup. -/
noncomputable section
set_option autoImplicit false
open scoped Classical Matrix
namespace QIso.AxisFrame
open Matrix Glue.Frame Module
universe u v w t s
variable {K : Type v} [Field K] {I : Type w} [Fintype I] [DecidableEq I]
    {N : Type t} [Fintype N] [DecidableEq N] {J : Type s} [Fintype J] [DecidableEq J]
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 14600
set_option synthInstance.maxHeartbeats 190000

namespace Split
variable (f : Split K I N)

def matrixOf (g : (N → K) ≃ₗ[K] (N → K)) (d : LinearEquiv.det g = 1) :
    SpecialLinearGroup N K :=
  ⟨LinearMap.toMatrix' g.toLinearMap,by
    rw [LinearMap.det_toMatrix',←LinearEquiv.coe_det,d]; rfl⟩

theorem acts (g : (N → K) ≃ₗ[K] (N → K)) (d : LinearEquiv.det g = 1) (x : N → K) :
    (matrixOf g d).val *ᵥ x = g x := by
  rw [←Matrix.toLin'_apply,matrixOf,Matrix.toLin'_toMatrix']; rfl

theorem sends (v : Split K I N) (g : (N → K) ≃ₗ[K] (N → K))
    (d : LinearEquiv.det g = 1) (e : Sends f.pair v.pair g) (x : SpecialLinearGroup I K) :
    matrixOf g d * f.push x * (matrixOf g d)⁻¹ = v.push x := by
  apply mul_inv_eq_iff_eq_mul.mpr
  apply Subtype.ext
  apply Matrix.ext_of_mulVec_single
  intro i
  have a : ∀ y, g (f.left y) = v.left y := e.1
  have b : ∀ y, v.right (g y) = f.right y := e.2
  rw [SpecialLinearGroup.coe_mul,SpecialLinearGroup.coe_mul,←mulVec_mulVec,←mulVec_mulVec,
    acts,acts,f.apply_push,v.apply_push,map_add,a,b]

theorem conjugate (v : Split K I N) (spare : Fintype.card I < Fintype.card N)
    (x : SpecialLinearGroup I K) : IsConj (f.push x) (v.push x) := by
  obtain ⟨g,d,e⟩ := special (by rwa [finrank_pi,finrank_pi]) f.valid v.valid
  exact isConj_iff.mpr ⟨_,f.sends v g d e x⟩

end Split

end QIso.AxisFrame

