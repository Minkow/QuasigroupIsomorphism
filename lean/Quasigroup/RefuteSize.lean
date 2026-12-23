import Quasigroup.RefuteComplete
import Quasigroup.MillerTable

/-! Charge at most one instruction to each node of the actual generator search. A collision that is visible to the checker does not need an instruction. -/
set_option autoImplicit false
namespace QIso.Refute
open Miller Equiv Finset
universe u v
variable {α : Type u} {n k b : ℕ}
variable [DecidableEq α] {x y : α} {f : Perm α}
  (d : Miller.Order α) (P Q : Table α) (s : Partial α)
variable [Fintype α]

open Miller.Order Soluble

theorem measure (k : ℕ) : (write d P Q k s).length ≤ (d.search P Q k s).nodes := by
  induction k generalizing s with
  | zero => exact (s.leaf_size P Q).1.ge
  | succ k ih =>
    have small {x : α} (h : x ∉ s.keys) (y : α) :
        (child s (write d P Q k) h y).length ≤ (offer (d.search P Q k) s h y).nodes := by
      unfold child offer
      split
      · exact ih _
      exact Nat.zero_le _
    rw [write,search,writeStep,step]
    split
    next =>
      cases d.next P s.keys with
      | done _ => exact (s.leaf_size P Q).1.ge
      | product i j _ _ h => exact Nat.succ_le_succ (small h _)
      | root i h _ =>
        rw [tell,List.length_cons,List.length_flatMap,applyStep]
        let A := offer (d.search P Q k) s h
        change _ ≤ 1 + ((d.list.map A).map Outcome.nodes).sum
        rw [List.map_map,Nat.add_comm 1]
        exact Nat.succ_le_succ (List.sum_le_sum (fun y _ => small h y))
    next => exact le_rfl

theorem tokens (P Q : Table (Fin n)) :
    (stream (standard n) P Q n).length ≤ (Miller.solve P Q).nodes := by
  rw [Miller.solve,Order.solve,Fintype.card_fin]
  exact measure _ _ _ _ _

theorem length [NeZero n] (P Q : Table (Fin n)) :
    (stream (standard n) P Q n).length ≤ (n+1)*n^(n.log2+1) :=
  (tokens P Q).trans (Miller.specification P Q).2.2.2

end QIso.Refute

