import Quasigroup.SweepAttach

/-! At one root, combine all successful guesses immediately. Only the union is required to be a coset. Correctness covers empty menus and repeated successful representatives. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Sweep
open Short Schreier Glue Equiv Finset
universe u v w t
variable {G : Type u} [Group G] {X : Type v} {Y : Type w}
  {r : G} {L : List G} {s : State G}
open Grow
variable {α : Type u} [Fintype α] {A B : Set α}
  {P Q : Table α} {f : Perm α}
open Geometry Follow
variable {S T : Finset α} {H : Stage P} {K : Stage Q}
variable {H' : Stage P} {K' : Stage Q} {o : Sheet H K}
namespace Problem
variable (d : Problem H K)

open Records

omit [Fintype α] in
theorem union {I : Type v} [Fintype I] (l : I → State (Perm α))
    (cover : ∀ f, f ∈ d.target.accepts ↔ ∃ i, Has (l i) f) :
    d.Exact (join (univ.toList.map l)) := by
  let g := Soluble.ternary (fun f => f ∈ d.target.accepts) (fun a b c u v w =>
    d.target.closed a u b v c w)
  refine union_correct g _ ?_
  intro f
  rw [show g.accepts f ↔ ∃ i, Has (l i) f from cover f]
  constructor
  · rintro ⟨i,t⟩
    exact ⟨_,List.mem_map.mpr ⟨i,mem_toList.mpr (mem_univ _),rfl⟩,t⟩
  rintro ⟨s,h,u⟩
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  exact ⟨i,u⟩

def extending (o : Sheet H K) (inc : H.S ⊆ H'.S) (K' : Stage Q) (a : Ink α) :
    Problem H' K' where
  ink := a
  need := o.data.read
  inside := o.inside.mono inc

variable (x : α) (u : P.gen (insert x (H.S : Set α)) = ↑H'.S)

include u in
omit [Fintype α] in
theorem inc : H.S ⊆ H'.S :=
  fun _ h => u.subset (P.seed _ (Or.inr h))

end Problem

end QIso.Sweep

