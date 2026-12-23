import Quasigroup.NumberWords
import Quasigroup.SiftAlign
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Enumerate possible displacements on a supplied base in a factored form. The procedure uses lists of vectors and bounded integers and does not enumerate the general linear group. -/
set_option autoImplicit false
namespace QIso.SmallMove
open Subgroup Short Schreier Glue
universe u v w
variable {G : Type u} [Group G] {X : Type v} [AddCommGroup X] [DistribMulAction G X]
    {S W : List G} {U : List X} {b n a s p : ℕ}

open Numbering

def arrays (U : List X) (p a s : ℕ) :=
  let rows := words (words (List.finRange p) s) a
  (words U s).flatMap fun z =>
    rows.map fun c => (fun i : Fin a => ∑ j : Fin s, ((c i j).val) • z j)

theorem array_count (U : List X) (p a s : ℕ) :
    (arrays U p a s).length = U.length^s * (p^s)^a := by
  simp [arrays,List.length_flatMap,word_count,List.sum_replicate]

variable [DecidableEq X]

def target (u : Fin a → X) (d : Fin a → X) (x : X) :=
  match (List.finRange a).find? (fun i => decide (u i = x)) with
  | none => x
  | some i => d i + x

theorem target_at (u : Fin a → X) (g : G) (x : X) (m : x ∈ List.ofFn u) :
    g • x = target u (fun i => g • u i - u i) x := by
  rw [target]
  cases h : (List.finRange a).find? (fun i => decide (u i = x)) with
  | none =>
    obtain ⟨i,e⟩ := List.mem_ofFn.mp m
    exact (List.find?_eq_none.mp h i (List.mem_finRange _) (decide_eq_true e)).elim
  | some i =>
    have t := List.find?_some h
    have e : u i = x := of_decide_eq_true t
    simp [e]

def deck (U : List X) (p s : ℕ) (u : Fin a → X) (S : List G) :=
  let H := Sims.table (List.ofFn u) U.length S
  (arrays U p a s).map fun f => Sims.align (List.ofFn u) H (target u f)

theorem deck_length (size : U.length = p^a) (s : ℕ) (u : Fin a → X) (S : List G) :
    (deck U p s u S).length = p^(2*a*s) := by
  rw [deck,List.length_map,array_count,size,←pow_mul,←pow_mul,←pow_add]
  congr 1
  ring

end QIso.SmallMove

