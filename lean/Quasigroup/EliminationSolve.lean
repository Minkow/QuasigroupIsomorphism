import Quasigroup.EliminationStep

/-! Exact rejection and affine-kernel output for any finite list of
scalar equations over any field with decidable equality. -/
set_option autoImplicit false
namespace QIso.Elimination
universe u v w i t
variable {K : Type u} [Field K] {C : Type v}

open Submodule
variable {V : Type w} [AddCommGroup V] [Module K V]

variable [DecidableEq K]
namespace Storage
variable (S : Storage K V C) (L : List (Equation K V)) (D : Flat C)

def solve := run S.add (L.map S.encode) D

theorem correct (x : V) :
    S.denotes (S.solve L D) x ↔ S.inFlat D x ∧ ∀ r ∈ L, r.Holds x := by
  induction L generalizing D with
  | nil => simp [solve,run,denotes]
  | cons r rs ih =>
    have recu : S.solve (r :: rs) D =
        (step S.add (S.encode r) D).bind (S.solve rs) := rfl
    have t := S.one r D x
    rw [recu]
    cases h : step S.add (S.encode r) D with
    | none =>
      rw [h] at t
      simp only [Option.bind_none,denotes,reduceCtorEq,false_and,exists_false] at t ⊢
      exact iff_of_false id (fun a => t.mpr ⟨a.1,a.2 r List.mem_cons_self⟩)
    | some E =>
      rw [h] at t
      simp only [denotes,Option.some.injEq,exists_eq_left'] at t
      rw [Option.bind_some,ih,t,List.forall_mem_cons,and_assoc]

variable {S L D} {E : Flat C}

theorem success (h : S.solve L D = some E) (x : V) :
    S.inFlat E x ↔ S.inFlat D x ∧ ∀ r ∈ L, r.Holds x := by
  simpa only [denotes,h,Option.some.injEq,exists_eq_left'] using S.correct L D x

theorem directions (h : S.solve L D = some E) : E.dirs.length = D.dirs.length :=
  length S.add (L := L.map S.encode) h

theorem reject : S.solve L D = none ↔ ¬∃ x, S.inFlat D x ∧ ∀ r ∈ L, r.Holds x := by
  constructor
  · rintro h ⟨x,m,t⟩
    obtain ⟨_,e,_⟩ := (S.correct L D x).mpr ⟨m,t⟩
    rw [h] at e
    cases e
  intro e
  cases h : S.solve L D with
  | none => rfl
  | some E => exact (e ⟨_,(success h _).mp (S.center E)⟩).elim

theorem returns {x : V} (a : S.inFlat D x) (b : ∀ r ∈ L, r.Holds x) :
    ∃ E, S.solve L D = some E := by
  obtain ⟨E,h,_⟩ := (S.correct L D x).mpr ⟨a,b⟩
  exact ⟨E,h⟩

end Storage

end QIso.Elimination
