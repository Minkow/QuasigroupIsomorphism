import Quasigroup.SolubleAlgorithm

/-! The measured traversal stores aggregate cost in its last field. Comparing it to the original traversal preserves states and node counts, including early rejection. -/
set_option autoImplicit false
namespace QIso.MaskMeter
open Short Schreier Glue Soluble
universe u v w z r
variable {G : Type u} {X : Type v} {k : ℕ}
set_option maxHeartbeats 480000

structure Same (k : ℕ) (a b : Outcome G) : Prop where
  eq : a.state = b.state
  nodes : a.nodes = b.nodes
  cost : a.leaves ≤ k*b.leaves

theorem empty (s : State G) : Same k (idle s) (idle s) :=
  ⟨rfl,rfl,Nat.zero_le _⟩

theorem add {a b c d : Outcome G} (p : Same k a b) (q : Same k c d) :
    Same k (thenRun a c) (thenRun b d) := by
  refine ⟨q.eq,congrArg₂ Nat.add p.nodes q.nodes,?_⟩
  rw [thenRun,thenRun,Nat.mul_add]
  exact Nat.add_le_add p.cost q.cost

abbrev Follows (k : ℕ) (f g : Routine G X) := ∀ u S U, Same k (f u S U) (g u S U)

theorem seq {f g : Routine G X} (h : Follows k f g) (s : State G) (L : List (List X)) :
    Same k (Soluble.sequence f s L) (Soluble.sequence g s L) := by
  induction L generalizing s with
  | nil => rw [Soluble.sequence,Soluble.sequence]; exact empty _
  | cons v L ih =>
    cases s with
    | none => rw [Soluble.sequence,Soluble.sequence]; exact empty _
    | some z =>
      obtain ⟨u,T⟩ := z
      rw [Soluble.sequence,Soluble.sequence]
      have e := h u T v
      exact add e (by rw [e.eq];exact ih _)

end QIso.MaskMeter

