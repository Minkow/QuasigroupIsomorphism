import Quasigroup.FrameMoveRealize

/-! Commuting with the individual slot projectors characterizes the image, including coincident isomorphic blocks. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Plot.Move
open Finset Short Glue Schreier Flatten ScalarOrbit
universe u v w
variable {s t r : Shape.{u}} {B C : Block.{u}} {Z : Type v}
open Assembly Palette

def projection (i : Focus s) : Cell s →+ Cell s :=
  (put (Panel.product s) i).comp (get (Panel.product s) i)

def component (a : AddAut (Cell s)) (i : Focus s) : i.axis.V →+ i.axis.V :=
  (get (Panel.product s) i).comp (a.toAddMonoidHom.comp (put (Panel.product s) i))

def respects (a : AddAut (Cell s)) :=
  ∀ (i : Focus s) x, a (projection i x) = projection i (a x)

theorem respects_move (g : Move s s) : respects (action s g) := by
  obtain ⟨a,h⟩ := diagonal g
  intro i x
  change g.act (put (Panel.product s) i (get (Panel.product s) i x)) = put (Panel.product s) i (get (Panel.product s) i (g.act x))
  rw [put_at _ _ _ _ h,h]

variable {a : AddAut (Cell s)} (h : respects a)
include h

theorem component_at (i : Focus s) (x : Cell s) :
    component a i (get (Panel.product s) i x) = get (Panel.product s) i (a x) := by
  have f := congrArg (get (Panel.product s) i) (h i x)
  change _ = get (Panel.product s) i (put (Panel.product s) i (get (Panel.product s) i (a x))) at f
  rw [Assembly.same] at f
  exact f

theorem components_onto (i : Focus s) : Function.Surjective (component a i) := by
  intro z
  obtain ⟨x,rfl'⟩ := a.surjective (put (Panel.product s) i z)
  exact ⟨get (Panel.product s) i x,by rw [component_at h,rfl',Assembly.same]⟩

theorem in_range : a ∈ (action s).range := by
  let k : Choices s := fun i =>
    AddEquiv.ofBijective (component a i)
      ⟨Finite.injective_iff_surjective.mpr (components_onto h i),components_onto h i⟩
  refine ⟨realize s k,AddEquiv.ext fun x => (Panel.product s).injective ?_⟩
  funext i
  exact (realized k i x).trans (component_at h i x)

end QIso.Plot.Move

