import Quasigroup.ChartAlphabet

/-! List a multiset in alphabet order without using any chosen ordering of its occurrences. A repeated name is processed only once. -/
set_option autoImplicit false
namespace QIso.WindowRun
open Finset
universe u v
variable {Ω : Type v} {G : Type u} {p r : ℕ}
set_option maxHeartbeats 1550000
set_option synthInstance.maxSize 17200
set_option synthInstance.maxHeartbeats 295000

open Geometry Geometry.Walk
variable {A : Type u} [DecidableEq A] {names : List A} {s : ℕ}

def arrange (names : List A) (x : Multiset A) :=
  names.dedup.flatMap (fun a => List.replicate (x.count a) a)

theorem visits (x : Multiset A) (a : A) (h : names.Nodup) :
    (names.flatMap (fun b => List.replicate (x.count b) b)).count a =
      if a ∈ names then x.count a else 0 := by
  induction names with
  | nil => simp
  | cons b L ih =>
    obtain ⟨ne,d⟩ := List.nodup_cons.mp h
    rw [List.flatMap_cons,List.count_append,ih d,List.count_replicate]
    by_cases e : b = a
    · subst b; simp [ne]
    simp [e,Ne.symm e]

theorem arranged (all : ∀ a, a ∈ names) (x : Multiset A) :
    (arrange names x : Multiset A) = x := by
  apply Multiset.ext.mpr
  intro a
  rw [Multiset.coe_count,arrange,visits x a (List.nodup_dedup _),if_pos (List.mem_dedup.mpr (all _))]

theorem arranged_length (all : ∀ a, a ∈ names) (x : Multiset A) :
    (arrange names x).length = x.card := congrArg Multiset.card (arranged all x)

end QIso.WindowRun

