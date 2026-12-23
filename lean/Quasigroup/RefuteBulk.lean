import Quasigroup.RefuteBatch

/-! Each integer is smaller than 2^(2b). The number of integers in all streams is bounded by the sum of the actual search node counts. -/
set_option autoImplicit false
namespace QIso.Refute
open Miller Equiv Finset
universe u v
variable {α : Type u} {n k b : ℕ}
variable (P Q : Table (Fin n))

def amount (v : Bundle) := (v.map List.length).sum

theorem bound [NeZero n] (l : List (Query n)) :
    amount (pack l) ≤ l.length*((n+1)*n^(n.log2+1)) := by
  rw [amount,pack,List.map_map]
  apply Miller.Count.sum
  intro i _
  exact (weight i.1 i.2).1.trans (Miller.specification _ _).2.2.2

theorem sum (l : List (Query n)) :
    amount (pack l) ≤ (l.map (fun i => (Miller.solve i.1 i.2).nodes)).sum := by
  rw [amount,pack,List.map_map]
  exact List.sum_le_sum fun q _ => (weight q.1 q.2).1

theorem range (l : List (Query n)) :
    ∀ w ∈ pack l, ∀ i ∈ w, i < 2^((n.log2+1)*2) := by
  intro w h
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp h
  exact (weight q.1 q.2).2

end QIso.Refute

