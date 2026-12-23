import Quasigroup.RowGraphScan

/-! A successful guard certifies at most n pairs. Hence at most n squared ordered products are read in one expansion, even when that expansion detects a collision. -/
set_option autoImplicit false
namespace QIso.RowGraph
open Glue Equiv Function
universe u v w
variable {α : Type u} {β : Type v} {γ : Type w}
    (P : Table α) (Q : Table β) (e : α ≃ β) (A : Set α)
set_option maxHeartbeats 2800000
open Finset
variable [Fintype α] [DecidableEq α] [DecidableEq β]
    (ink : α → β → Bool) (S : Finset (α × β))
open BatchSeed Glue.Grow

theorem bound (i : ℕ) :
    (scan P Q ink i S).checks ≤ i ∧
    (scan P Q ink i S).products ≤ i * (Fintype.card α)^2 := by
  induction i generalizing S with
  | zero => simp [scan]
  | succ i ih =>
    by_cases b : safe ink S = true
    · rw [scan,if_pos b]
      dsimp only
      have c := Nat.pow_le_pow_left (small S ((safe_iff ink S).mp b).1) 2
      have d := ih (expand (pair P Q) S)
      rw [Nat.succ_mul]
      split
      · exact ⟨by simp,c.trans (Nat.le_add_left _ _)⟩
      exact ⟨Nat.succ_le_succ d.1,Nat.add_le_add d.2 c⟩
    simp [scan,b]

def run (X : Finset α) :=
  scan P Q ink (Fintype.card α+1) (X.image (fun x => (x,e x)))

theorem run_iff (X : Finset α) : (run P Q e ink X).yes = true ↔
    Extends P Q e ↑X (fun x y => ink x y = true) := by
  rw [run,RowGraph.exact P Q ink _ _ (by omega),Finset.coe_image]
  exact criterion

theorem bill (X : Finset α) :
    (run P Q e ink X).checks ≤ Fintype.card α+1 ∧
    (run P Q e ink X).products ≤ (Fintype.card α+1)*(Fintype.card α)^2 := bound _ _ _ _ _

end QIso.RowGraph

