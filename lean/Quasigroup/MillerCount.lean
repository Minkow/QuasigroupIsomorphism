import Quasigroup.MillerReserve

/-! A bound on the actual number of recursive nodes and leaves, counting failed images as leaves even when the rejection is immediate. -/
set_option autoImplicit false
namespace QIso.Miller
open Finset Equiv Short Schreier Glue Soluble
universe u v w
variable {α : Type u} [DecidableEq α] [Fintype α] {P Q : Table α}
  {x y z : α} {f : Perm α} {n k b : ℕ}

def Count (k r : ℕ) (w : Report α) := w.leaves ≤ r ∧ w.nodes ≤ (k+1)*r

namespace Count
variable {r : ℕ} {w : Report α}
omit [Fintype α] [DecidableEq α] in
theorem terminal (p : 0 < r) (n : w.nodes = 1) (l : w.leaves = 1) : Count k r w :=
  ⟨l.le.trans p,n.le.trans (Nat.mul_pos (Nat.succ_pos k) p)⟩

omit [Fintype α] [DecidableEq α] in
theorem failure (p : 0 < r) : Count k r (rejected α) := terminal p rfl rfl

omit [Fintype α] [DecidableEq α] in
theorem more (p : 0 < r) (h : Count k r w) : Count (k+1) r (Order.countOne w) :=
  ⟨h.1,by
    change w.nodes+1 ≤ _
    rw [Nat.succ_mul _ r]
    exact Nat.add_le_add h.2 p⟩

omit [Fintype α] [DecidableEq α] in
theorem sum {γ : Type v} (l : List γ) (c : γ → ℕ) {r : ℕ} (u : ∀ t ∈ l, c t ≤ r) :
    (l.map c).sum ≤ l.length*r := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,add_comm _ r]
    exact Nat.add_le_add (u x List.mem_cons_self) (ih (fun i h => u _ (List.mem_cons_of_mem _ h)))

theorem gather [Nonempty α] (d : Order α) (f : α → Report α) (p : 0 < r)
    (u : ∀ x, Count k r (f x)) :
    Count (k+1) (Fintype.card α*r) (d.gather (d.list.map f)) := by
  let l := d.list.map f
  have v (w) (h : w ∈ l) : Count k r w := by
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
    exact u x
  have m := sum l Outcome.leaves (fun w h => (v w h).1)
  have j := sum l Outcome.nodes (fun w h => (v w h).2)
  have e : l.length = Fintype.card α := (List.length_map f).trans d.length
  rw [e] at m j
  refine ⟨m,?_⟩
  change 1+(l.map Outcome.nodes).sum ≤ _
  rw [Nat.succ_mul _ (Fintype.card α*r),add_comm _ (Fintype.card α*r)]
  rw [Nat.mul_left_comm] at j
  exact Nat.add_le_add (Nat.mul_pos Fintype.card_pos p) j

end Count

end QIso.Miller

