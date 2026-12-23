import Quasigroup.FlagBudgetMoves

/-! The recursion takes linear depth even with single-choice steps and merges. A separate depth weight avoids rounding any event price. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FlagBudget
universe u v w
variable {τ x y z t c : ℝ} {a b d k n : ℕ}
open Piece
variable {L M : Row} {D E : Board}

def pace : Piece → ℝ
  | live m => 3*m.val-1
  | locked _ => 1

def rest (L : Row) := (L.map pace).sum
def depth (D : Board) := rest D.flatten

theorem row_depth (L : Row) : 0 ≤ rest L ∧ rest L ≤ 3*load L := by
  induction L with
  | nil => simp [rest,load]
  | cons u L ih =>
    rw [rest,List.map_cons,List.sum_cons,load,List.map_cons,List.sum_cons,mul_add]
    have f : 0 ≤ pace u ∧ pace u ≤ 3*weight u := by
      cases u with
      | live m | locked m =>
        rw [pace,weight]
        constructor <;> linarith [m.2]
    exact ⟨add_nonneg f.1 ih.1,add_le_add f.2 ih.2⟩

theorem depth_bounds (D : Board) : 0 ≤ depth D ∧ depth D ≤ 3*mass D :=
  row_depth _

theorem Rule.faster (r : Rule τ L M t) : rest M + 1 ≤ rest L := by
  cases r <;> simp only [rest,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    pace,plus,add_zero]
  · rename_i m _
    linarith [m.2]
  · norm_num
  · linarith
  · rename_i m
    linarith [m.2]
  · rename_i m _
    linarith [m.2]
  rename_i m _
  linarith [m.2]

theorem Move.faster (u : Move τ D E t) : depth E + 1 ≤ depth D := by
  obtain ⟨P,Q,l,r,L,M,h,rfl,rfl⟩ := u
  have g := h.faster
  unfold rest at g
  simp [depth,rest,List.map_append]
  linarith

end QIso.FlagBudget

