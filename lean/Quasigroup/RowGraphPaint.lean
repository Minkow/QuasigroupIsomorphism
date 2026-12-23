import Quasigroup.RowGraphBill
import Quasigroup.OutlinePaint

/-! For the unary labels of the outer program the graph check reads the rectangular predicate directly. There is no equality test on sets of ambient points. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.RowGraph
open Glue Equiv Function Outline
universe u v w
variable {α : Type u} {β : Type u} {δ : Type v} [Fintype α] [DecidableEq α] [DecidableEq β]
    (P : Table α) (Q : Table β) (e : α ≃ β) (X : Finset α)
    (c : Follow.Ink δ) (i : α → δ) (j : β → δ) (ink : α → β → Bool)
    (fits : ∀ x y, ink x y = true ↔ c.fit (i x) (j y))
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 15000

include fits in
theorem paints : (run P Q e ink X).yes = true ↔
    Test P Q (source c i) (target c j) e ↑X := by
  rw [run_iff]
  constructor
  · rintro ⟨f,m,t,p⟩
    exact ⟨f,m,t,fun _ y h => (tag_iff c _ _).mpr ((fits _ _).mp (p _ (h 0)))⟩
  rintro ⟨f,m,t,p⟩
  exact ⟨f,m,t,fun x h => (fits _ _).mpr ((tag_iff c _ _).mp
    (p () (fun _ => x) (fun _ => h)))⟩

def fromInk (x : α) (y : β) := decide (c.fit (i x) (j y))

theorem reads : (run P Q e (fromInk c i j) X).yes = true ↔
    Test P Q (source c i) (target c j) e ↑X :=
  paints P Q e X c i j _ (fun _ _ => decide_eq_true_iff)

end QIso.RowGraph

