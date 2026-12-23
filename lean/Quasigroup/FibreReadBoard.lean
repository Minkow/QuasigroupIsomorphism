import Quasigroup.FibreReadJoint
import Quasigroup.FibreScaleRoom

/-! Use the disjoint union of the base display and one row, without allocating positions for the original preimage group. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreRead
open Equiv Short Schreier Glue Glue.Family Outline BatchWalk Sweep
universe u
variable {α β δ O G : Type u} [Fintype α] [Group O] [Group G]
    {P : Table α} {V : Family P} {a n k c : ℕ} {ε : ℝ}
    {b : V.Names → ℝ} {D : Call V a b O}
set_option maxHeartbeats 3800000
set_option synthInstance.maxSize 19000
set_option synthInstance.maxHeartbeats 350000
open Active FibreArchive
variable {Q : Table β} {w : Follow.Ink δ} {i : α → δ} {j : β → δ} {e : α ≃ β}
    (U : Origin D Q w i j e n k) {R : Rows D G} {J : V.Strip a}
namespace Slice
variable (s : Slice R J)

open FibreAction
variable (B : Board G)

def row : Board (s.Joint U) where
  X := ↥(V.row J.val)
  labels := alphabet _
  act := s.action U

def board := B.join (s.row U) (s.project U)

theorem based (h : B.Based) : (s.board U B).Based := by
  intro x q
  obtain ⟨p,v⟩ := (B.fixes _ _ _).mp q
  exact Subtype.ext (Prod.ext (h _ p) v)

theorem degree (big : Fintype.card α ≤ n) : (s.board U B).degree ≤ B.degree + n := by
  rw [board,Board.degree_join]
  exact Nat.add_le_add_left ((Nat.card_le_card_of_injective _ Subtype.val_injective).trans
    (Nat.card_eq_fintype_card.trans_le big)) _

end Slice

end QIso.FibreRead

