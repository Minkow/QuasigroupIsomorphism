import Quasigroup.SpecialFrames
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-! Insert a special linear group along a split frame. The rectangular determinant identity gives determinant one without completing any bases. -/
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

structure Split (K : Type v) [Field K] (I : Type w) (N : Type t) where
  pair : Pair K (I → K) (N → K)
  valid : Valid pair

namespace Split
variable (f : Split K I N)

abbrev left := f.pair.1
abbrev right := f.pair.2

omit [Fintype I] [DecidableEq I] [Fintype N] [DecidableEq N] in
theorem eval (x : I → K) : f.right (f.left x) = x := f.valid.eval x

def matrix (g : SpecialLinearGroup I K) :=
  1 + LinearMap.toMatrix' f.left * (g.val-1) * LinearMap.toMatrix' f.right

theorem det (g : SpecialLinearGroup I K) : (f.matrix g).det = 1 := by
  rw [matrix,Matrix.det_one_add_mul_comm,←Matrix.mul_assoc,←LinearMap.toMatrix'_comp,
    show f.right.comp f.left = LinearMap.id from f.valid,LinearMap.toMatrix'_id,Matrix.one_mul,
    add_sub_cancel,g.property]

theorem apply_matrix (g : SpecialLinearGroup I K) (x : N → K) :
    f.matrix g *ᵥ x = x + f.left (g.val *ᵥ f.right x - f.right x) := by
  rw [matrix,Matrix.add_mulVec,Matrix.one_mulVec,←mulVec_mulVec,←mulVec_mulVec,
    Matrix.sub_mulVec,Matrix.one_mulVec,←Matrix.toLin'_apply (LinearMap.toMatrix' f.right),
    Matrix.toLin'_toMatrix',←Matrix.toLin'_apply (LinearMap.toMatrix' f.left),
    Matrix.toLin'_toMatrix']

end Split

end QIso.AxisFrame

