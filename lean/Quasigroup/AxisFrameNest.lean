import Quasigroup.AxisFrameMap

/-! Insertion commutes with composition of frames. Two insertions commute whenever their retractions kill the opposite images. -/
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

def nest (g : Split K J I) : Split K J N where
  pair := (f.left.comp g.left,g.right.comp f.right)
  valid := by
    apply LinearMap.ext
    intro x
    change g.right (f.right (f.left (g.left x))) = x
    rw [f.eval,g.eval]

theorem nested (g : Split K J I) (x : SpecialLinearGroup J K) :
    f.push (g.push x) = (f.nest g).push x := by
  apply Subtype.ext
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [apply_push,apply_push,apply_push,add_sub_cancel_left]
  rfl

omit [Fintype I] [DecidableEq I] [Fintype N] [DecidableEq N] [Fintype J] [DecidableEq J] in
theorem far (g : Split K J N) (h : ∀ x, f.right (g.left x) = 0) (x y) :
    f.right (x + g.left y) = f.right x := by rw [map_add,h,add_zero]

theorem commute (g : Split K J N)
    (h : ∀ x, f.right (g.left x) = 0) (e : ∀ x, g.right (f.left x) = 0)
    (u : SpecialLinearGroup I K) (v : SpecialLinearGroup J K) :
    Commute (f.push u) (g.push v) := by
  apply Subtype.ext
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [SpecialLinearGroup.coe_mul,SpecialLinearGroup.coe_mul,←mulVec_mulVec,←mulVec_mulVec,
    f.apply_push,g.apply_push,g.apply_push,f.apply_push,f.far g h,g.far f e]
  abel

end Split

end QIso.AxisFrame

