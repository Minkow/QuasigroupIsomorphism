import Quasigroup.BatchAllTable

/-! A lookup in a complete table of answers is independent of its default. The scanned sequence may contain duplicate keys. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.BatchAll
open Equiv Short Schreier Glue Carry KnownBoard Clifford PrimeCuts NameBoard Sweep
universe u v w t
variable {G : Type u} [Group G] {D α β : Type u} {P : Table α} {V : Family P}
  {n c k : ℕ} {ε : ℝ} {s : State G}
set_option maxHeartbeats 4100000
set_option synthInstance.maxSize 17600
set_option synthInstance.maxHeartbeats 360000
open BatchRoot

open FlagScan

variable {I : Type v} {F : I → Type w}

theorem ignores [DecidableEq I] (L : List (Σ i, F i)) (p q : ∀ i, F i)
    (i : I) (r : i ∈ L.map Sigma.fst) :
    L.foldr Deck.put p i = L.foldr Deck.put q i := by
  induction L with
  | nil => simp at r
  | cons x L ih =>
    rw [List.foldr_cons,List.foldr_cons,Deck.put,Deck.put]
    by_cases e : i = x.fst
    · subst i
      rw [Function.update_self,Function.update_self]
    rw [Function.update_of_ne e,Function.update_of_ne e]
    exact ih ((List.mem_cons.mp r).resolve_left e)

theorem no_fallback (A : Deck I) (f b : ∀ i, F i) :
    letI := A.dec
    (A.cache f).get = (A.cache f).rows.foldr Deck.put b := by
  letI := A.dec
  funext i
  exact ignores (A.cache f).rows f b i (by simp [Deck.cache,Function.comp_def,A.all])

end QIso.BatchAll

