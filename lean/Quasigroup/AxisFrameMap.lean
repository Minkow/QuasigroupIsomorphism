import Quasigroup.AxisFramePush

/-! The extension multiplies exactly. Its action changes only the image of the frame, and the retraction reads off the small action. -/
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

theorem retract (g : SpecialLinearGroup I K) (x : N → K) :
    f.right (f.matrix g *ᵥ x) = g.val *ᵥ f.right x := by
  rw [apply_matrix,map_add,eval,add_sub_cancel]

def push : SpecialLinearGroup I K →* SpecialLinearGroup N K where
  toFun g := ⟨f.matrix g,f.det g⟩
  map_one' := by
    apply Subtype.ext
    simp [matrix]
  map_mul' g h := by
    apply Subtype.ext
    apply Matrix.ext_of_mulVec_single
    intro i
    let x : N → K := (Pi.single i (1 : K))
    change f.matrix (g*h) *ᵥ x = (f.matrix g * f.matrix h) *ᵥ x
    rw [←mulVec_mulVec,f.apply_matrix g,f.retract,f.apply_matrix,f.apply_matrix,
      SpecialLinearGroup.coe_mul,←mulVec_mulVec,map_sub,map_sub,map_sub]
    abel

theorem apply_push (g : SpecialLinearGroup I K) (x : N → K) :
    (f.push g).val *ᵥ x = x + f.left (g.val *ᵥ f.right x - f.right x) :=
  f.apply_matrix g x

theorem effect (g : SpecialLinearGroup I K) (x : I → K) :
    (f.push g).val *ᵥ f.left x = f.left (g.val *ᵥ x) := by
  rw [apply_push,eval,map_sub,add_sub_cancel]

theorem inj : Function.Injective f.push := by
  intro g h e
  apply Subtype.ext
  apply Matrix.ext_of_mulVec_single
  intro i
  apply Function.LeftInverse.injective (f := f.left) (g := f.right) f.eval
  rw [←effect,←effect,e]

end Split

end QIso.AxisFrame

