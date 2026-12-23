import Quasigroup.FrameMoveGroup
import Quasigroup.ScalarOrbitCombine
import Quasigroup.SiftCost

/-! The returned elements are changes relative to a fixed identification of the target axes. The membership procedure acts on cells, where it is faithful. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Plot.Move
open Finset Short Glue Schreier Flatten ScalarOrbit
universe u v w
variable {s t r : Shape.{u}} {B C : Block.{u}} {Z : Type v}

abbrev Constraints (s t : Shape.{u}) := List (Condition (Cell s) (Cell t))

def member (s : Shape.{u}) : Move s s → List (Move s s) → Bool :=
  let l := Palette.enumeration (Cell s)
  Sims.member l l.length

theorem member_ok (x : Move s s) (L : List (Move s s)) :
    member s x L = true ↔ x ∈ groupOf L := Sims.faithful (Palette.all _) x L

variable (e₀ : Move s t) (L : Suite s t)
    (solve : Constraints s t → State (Move s s))

def finish : State (Move s s) := combine e₀.act (member s) L solve

theorem same_action (g : Move s s) :
    (e₀.based g).act = move e₀.act g := AddEquiv.ext (e₀.at_base g)

def Works (L : Suite s t) (solve : Constraints s t → State (Move s s)) :=
  ∀ l ∈ L, (reply (solve l)).Correct (fun g => Loose (e₀.based g).act l)

theorem finished (F : Cell s → Z) (y : Cell t → Z)
    (h : Works e₀ L solve)
    (c : ∀ e : Move s t, (∃ l ∈ L, Meets e.act l) ↔ ∀ x, y (e.act x) = F x) :
    (reply (finish e₀ L solve)).Correct (fun g => ∀ x, y ((e₀.based g).act x) = F x) := by
  have v := fun g => c (e₀.based g)
  simp_rw [same_action] at v ⊢
  unfold Works at h
  simp_rw [same_action] at h
  exact combine_correct _ member_ok F y L solve h v

theorem finish_size {g : Move s s} {S : List (Move s s)}
    (h : finish e₀ L solve = some (g,S)) : 2^S.length ≤ Nat.card (Move s s) :=
  combine_size _ member_ok _ _ h

end QIso.Plot.Move

