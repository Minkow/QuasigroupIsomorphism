import Quasigroup.CatalogPool

/-! When two parts of the tree ask the same question, any one of their short lists will do. No disjointness assumption is used. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Catalog
open Finset
universe u v w i j a b c s t
variable {Ω : Type u} {J : Type v} {A : Type w} {B : Type i} {I : Type j}
    {D : J → Ω → Prop} {eval : Ω → A → B} {n m k r : ℕ}

variable [Fintype I] {P : I → Pool J A B}

def gather (P : I → Pool J A B) : Pool J A B where
  asks := univ.biUnion (fun i => (P i).asks)
  offer y x := if h : ∃ i, x ∈ (P i).asks then (P h.choose).offer y x else ∅

theorem gather_good (h : ∀ i, Good D eval k (P i)) :
    Good D eval k (gather P) := by
  intro j x m
  have a : ∃ i, x ∈ (P i).asks := by simpa [gather] using m
  simp only [gather,dif_pos a]
  exact h _ _ _ a.choose_spec

theorem each {u v : A → B} :
    Agrees (gather P) u v ↔ ∀ i, Agrees (P i) u v := by
  constructor
  · intro a i x m
    exact a x (mem_biUnion.mpr ⟨i,mem_univ i,m⟩)
  · intro a x m
    obtain ⟨i,_,y⟩ := mem_biUnion.mp m
    exact a i x y

theorem gather_length (P : I → Pool J A B) :
    (gather P).asks.card ≤ ∑ i, (P i).asks.card := card_biUnion_le

end QIso.Catalog

