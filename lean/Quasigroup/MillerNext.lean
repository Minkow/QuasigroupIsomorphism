import Quasigroup.MillerPartial

/-! A deterministic scan. Before guessing an image, check that no ordered pair of assigned entries can force another value. -/
set_option autoImplicit false
namespace QIso.Miller
open Finset Equiv Short Schreier Glue Soluble
universe u v w
variable {α : Type u} [DecidableEq α] [Fintype α] {P Q : Table α}
  {x y z : α} {f : Perm α} {n k b : ℕ}

structure Order (α : Type u) where
  list : List α
  full : ∀ x, x ∈ list
  unique : list.Nodup

def standard (n : ℕ) : Order (Fin n) :=
  ⟨List.finRange n,List.mem_finRange,List.nodup_finRange n⟩

inductive Instruction (P : Table α) (S : Finset α)
  | done (full : ∀ x, x ∈ S)
  | product (x y : α) (i : x ∈ S) (j : y ∈ S) (fresh : P.mul x y ∉ S)
  | root (x : α) (fresh : x ∉ S) (closed : P.Closed ↑S)

namespace Order
variable (d : Order α) (P : Table α) (S : Finset α)

omit [DecidableEq α] in
theorem length : d.list.length = Fintype.card α := by
  classical
  rw [← List.toFinset_card_of_nodup d.unique]
  have e : d.list.toFinset = univ :=
    eq_univ_iff_forall.mpr (fun x => List.mem_toFinset.mpr (d.full x))
  rw [e,card_univ]

def test (p : α × α) :=
  decide (p.1 ∈ S ∧ p.2 ∈ S ∧ P.mul p.1 p.2 ∉ S)

def next : Instruction P S :=
  match h : (d.list ×ˢ d.list).find? (test P S) with
  | some p =>
    have m : p.1 ∈ S ∧ p.2 ∈ S ∧ P.mul p.1 p.2 ∉ S := by
      simpa only [test,decide_eq_true_eq] using (List.find?_some h)
    .product p.1 p.2 m.1 m.2.1 m.2.2
  | none =>
    match t : d.list.find? (fun a => decide (a ∉ S)) with
    | some a => .root a (by simpa only [decide_eq_true_eq] using List.find?_some t) (by
        intro i j u v
        by_contra bad
        exact List.find?_eq_none.mp h (i,j) (List.mem_product.mpr ⟨d.full _,d.full _⟩)
          (decide_eq_true ⟨u,v,bad⟩))
    | none => .done (fun i => by
        by_contra bad
        exact List.find?_eq_none.mp t i (d.full i) (decide_eq_true bad))

end Order

end QIso.Miller

