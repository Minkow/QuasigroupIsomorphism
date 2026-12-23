import Quasigroup.FrameMoveCount

/-! Independent changes at all occurrences give one move, and the action homomorphism is faithful. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Plot.Move
open Finset Short Glue Schreier Flatten ScalarOrbit
universe u v w
variable {s t r : Shape.{u}} {B C : Block.{u}} {Z : Type v}
open Assembly Palette

def action (s : Shape.{u}) : Move s s →* AddAut (Cell s) where
  toFun := act
  map_one' := AddEquiv.ext (one_apply (s := s))
  map_mul' g h := AddEquiv.ext (mul_apply g h)

theorem faithful (s : Shape.{u}) : Function.Injective (action s) :=
  fun _ _ e => detect (DFunLike.congr_fun e)

abbrev Choices (s : Shape.{u}) := (i : Focus s) → AddAut i.axis.V

def realize : (s : Shape.{u}) → Choices s → Move s s
  | [], _ => nil
  | _::s, a => cons (a .here) (realize s fun i => a (.next i))

theorem realized (a : Choices s) :
    Aligned (Panel.product s) (Panel.product s) (realize s a).act a := by
  intro i x
  induction i with
  | here => rfl
  | @next B s i ih => exact ih (fun j => a (.next j)) (init B s x)

theorem diagonal (g : Move s s) :
    ∃ a : Choices s, Aligned (Panel.product s) (Panel.product s) g.act a := by
  induction s with
  | nil =>
    refine ⟨fun i => 1,?_⟩
    intro i
    cases i
  | cons B s ih =>
    cases g with
    | cons c e =>
      obtain ⟨a,ha⟩ := ih e
      refine ⟨fun i => ?_,?_⟩
      · cases i with
        | here => exact c
        | next j => exact a j
      intro i x
      cases i with
      | here => rfl
      | next j => exact ha j (init B s x)

end QIso.Plot.Move

