import Quasigroup.PaletteFocus

/-! The index of the product is the set of occurrences in order. Its cardinality is the arity, including when a block is used repeatedly. -/
noncomputable section
open scoped Classical
set_option autoImplicit false
namespace QIso.Panel
open Finset Plot Palette
universe u v w i j
variable {s t a b : Shape.{u}} {B C : Block.{u}} {L : Type v} {r W d p : ℕ}
  {η ζ : ℝ}

def uncons (B : Block.{u}) (s : Shape.{u}) : Focus (B::s) ≃ Option (Focus s) where
  toFun
    | .here => none
    | .next z => some z
  invFun
    | none => .here
    | some z => .next z
  left_inv z := by cases z <;> rfl
  right_inv z := by cases z <;> rfl

scoped instance positions : (s : Shape.{u}) → Fintype (Focus s)
  | [] => ⟨∅,fun x => by cases x⟩
  | B::s =>
    letI := positions s
    Fintype.ofEquiv (Option (Focus s)) (uncons B s).symm

theorem width : Fintype.card (Focus s) = s.length := by
  induction s with
  | nil => rfl
  | cons B s ih =>
    rw [Fintype.card_congr (uncons B s),Fintype.card_option,ih,List.length_cons]

end QIso.Panel

