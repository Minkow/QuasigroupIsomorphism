import Quasigroup.FlagBudgetHeight

/-! Six local rules cover small blocks, merging, a balanced split and a point list at either end. The third argument is an upper bound on log branching. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FlagBudget
universe u v w
variable {τ x y z t c : ℝ} {a b d k n : ℕ}
open Piece
variable {L M : Row} {D E : Board}

inductive Rule (τ : ℝ) : Row → Row → ℝ → Prop
  | finish (m : Mass) (h : m.val ≤ 20*τ) : Rule τ [live m] [locked m] (m.val^2)
  | combine (m n : Mass) (h : m.val+n.val ≤ 2*τ) :
    Rule τ [locked m,locked n] [locked (plus m n)] (m.val*n.val)
  | split (m n : Mass) (h : τ/2 ≤ m.val) (g : τ/2 ≤ n.val) :
    Rule τ [live (plus m n)] [live m,live n] (splitCost τ)
  | all (m : Mass) : Rule τ [live m] [locked m] (pointCost τ m.val)
  | left (m n : Mass) : Rule τ [live (plus m n)] [locked m,live n] (pointCost τ m.val)
  | right (m n : Mass) : Rule τ [live (plus m n)] [live n,locked m] (pointCost τ m.val)

theorem Rule.same (r : Rule τ L M t) : load M = load L := by
  cases r <;> simp [load,weight,plus,add_comm]

theorem Rule.decreases (p : 4 ≤ τ) (r : Rule τ L M t) : credit τ M + t + 1 ≤ credit τ L := by
  cases r <;> simp only [credit,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    cost,plus,add_zero]
  · exact small p (Subtype.property _) ‹_›
  · exact (join (Subtype.property _) (Subtype.property _) ‹_›).le
  · exact balance p ‹_› ‹_›
  · exact (whole p (Subtype.property _)).trans (live_bounds p (Subtype.property _)).1
  · exact partial_name p (Subtype.property _) _
  rw [add_comm (liveCost _ _)]
  exact partial_name p (Subtype.property _) _

def Move (τ : ℝ) (D E : Board) (t : ℝ) :=
  ∃ (P Q : Board) (l r L M : Row), Rule τ L M t ∧
    D = P ++ [l ++ L ++ r] ++ Q ∧ E = P ++ [l ++ M ++ r] ++ Q

theorem Move.same (u : Move τ D E t) : mass E = mass D ∧ E.length = D.length := by
  obtain ⟨P,Q,l,r,L,M,h,rfl,rfl⟩ := u
  have g := h.same
  unfold load at g
  simp [mass,load,List.map_append,g]

theorem Move.decreases (p : 4 ≤ τ) (u : Move τ D E t) :
    value τ E + t + 1 ≤ value τ D := by
  obtain ⟨P,Q,l,r,L,M,h,rfl,rfl⟩ := u
  have g := h.decreases p
  unfold credit at g
  simp [value,credit,List.map_append]
  linarith

end QIso.FlagBudget

