import Quasigroup.QueryStep

/-! Transport through a chain of arbitrary nested cosets. Compression
keeps the list logarithmic after every successful step. -/
set_option autoImplicit false
namespace QIso.Schreier
open Short Glue
universe u v
variable {G : Type u} [Group G]

inductive Plan : Goal G → Goal G → List (Query G) → Prop where
  | nil (A : Goal G) : Plan A A []
  | cons {A B C : Goal G} {q : Query G} {P : List (Query G)} :
      Link A B q → Plan B C P → Plan A C (q::P)

variable {A B C : Goal G} {P Q : List (Query G)}

theorem Plan.append (l : Plan A B P) (r : Plan B C Q) : Plan A C (P++Q) := by
  induction l with
  | nil => exact r
  | cons h _ ih => exact .cons h (ih r)

variable {member : G → List G → Bool} (ok : ∀ g s, member g s = true ↔ g ∈ groupOf s)
include ok

theorem Plan.correct (l : Plan A B P) {a : State G} (m : A.Matches a) :
    B.Matches (run member a P) := by
  induction l generalizing a with
  | nil => exact m
  | cons h _ ih => exact ih (h.refine ok m)

theorem Plan.answer (l : Plan A B P) {S : List G} (gen : groupOf S = A.source)
    (one : A.accepts 1) :
    (reply (run member (start S) P)).Correct B.accepts :=
  finish (l.correct ok (show A.Matches (start S) from ⟨one,gen⟩))

def compressed [Finite G] : State G → Prop
  | none => True
  | some (_,S) => 2^S.length ≤ Nat.card G

variable [Finite G]

theorem trim (S : List G) : 2^(select member S).length ≤ Nat.card G :=
  (short ok S).trans (Nat.card_le_card_of_injective _ Subtype.val_injective)

theorem step_compressed (q : Query G) (s : State G) : compressed (step member q s) := by
  cases s with
  | none => trivial
  | some a =>
    obtain ⟨r,S⟩ := a
    simp only [step]
    split
    · trivial
    exact trim ok _

theorem run_compressed {a : State G} (m : compressed a) (P : List (Query G)) :
    compressed (run member a P) := by
  induction P generalizing a with
  | nil => exact m
  | cons q _ ih => exact ih (step_compressed ok q a)

end QIso.Schreier
