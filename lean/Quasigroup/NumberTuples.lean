import Quasigroup.NumberLow
import Quasigroup.NumberEvaluation

/-! Target candidates for the long branch consist of evaluations of a target tuple at a single target input. Filter dependent tuples after evaluation. -/
set_option autoImplicit false
namespace QIso.Numbering
open Finset Cluster
universe u v w i j s t
variable {X : Type u} [AddCommGroup X] {Y : Type v} [AddCommGroup Y]
  {K : Type w} [Field K] [Module K Y] {r n R : ℕ}
  {B : Fin n → X →+ Y} {L : X →+ Y}
attribute [local instance] Interpolate.homEq
variable [Fintype X] [DecidableEq Y] [Fintype K]
  {A : List (X →+ Y)} {ks : List K}
variable [DecidableEq K] {xs : List X}

def candidates (K : Type w) [Field K] [Fintype K] [DecidableEq K] [Module K Y]
    (S : Finset (X →+ Y)) (n : ℕ) :=
  (univ ×ˢ tuples S n).biUnion fun z =>
    if freeAt K z.2 z.1 then {evals z.2 z.1} else ∅

theorem offered {S : Finset (X →+ Y)} {v : Fin n → Y} :
    v ∈ candidates K S n ↔
      LinearIndependent K v ∧ ∃ x B, (∀ i, B i ∈ S) ∧ evals B x = v := by
  rw [candidates,mem_biUnion]
  constructor
  · rintro ⟨⟨x,C⟩,m,e⟩
    obtain ⟨_,a⟩ := mem_product.mp m
    dsimp only at e
    split at e
    · next h =>
      rw [mem_singleton] at e
      subst v
      exact ⟨(test_independent x).mp h,x,C,Fintype.mem_piFinset.mp a,rfl⟩
    exact (notMem_empty _ e).elim
  rintro ⟨h,x,C,m,rfl⟩
  refine ⟨(x,C),mem_product.mpr ⟨mem_univ _,Fintype.mem_piFinset.mpr m⟩,?_⟩
  dsimp only
  rw [if_pos ((test_independent x).mpr h)]
  exact mem_singleton_self _

theorem amount (S : Finset (X →+ Y)) (n : ℕ) :
    (candidates K S n).card ≤ Fintype.card X*S.card^n := by
  apply (card_biUnion_le_card_mul _ _ 1 ?_).trans_eq
  · rw [mul_one,card_product,tuple_count,card_univ]
  intro z _
  split
  · rw [card_singleton]
  exact card_empty.trans_le (by decide)

end QIso.Numbering

