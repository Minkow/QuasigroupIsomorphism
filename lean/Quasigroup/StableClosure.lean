import Quasigroup.GreedyRank

/-! The actual two closure-update rules. The second coordinate of an
exchange may be outside the marked set. Restriction is taken *after*
proving this assertion. -/
noncomputable section
set_option autoImplicit false
namespace QIso.Geometry
open Finset
universe u
variable {X : Type u} [DecidableEq X] {s n : ℕ} {A : Finset X}

def traceFiber (A : Finset X) (F : Finset X → Finset X) (S : Finset X) (y : X) :=
  A.filter fun a => y ∈ F (insert a S)

structure Stable (A : Finset X) (s : ℕ) where
  F : Finset X → Finset X
  initial : ∀ {S}, S.card ≤ s → S ⊆ F S
  delete : ∀ {S}, S.card ≤ s → ∀ a ∈ S, F (S.erase a) ⊆ F S
  adjoin : ∀ {S}, S.card < s → ∀ a ∈ F S, F (insert a S) ⊆ F S
  fibres : ∀ {S}, S.card < s → ∀ y, y ∈ F S ∨ traceFiber A F S y ⊆ F (insert y S)

namespace Stable
variable (D : Stable A s) {S T : Finset X} {x y : X}

theorem mono (size : T.card ≤ s) (le : S ⊆ T) : D.F S ⊆ D.F T := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases e : T ⊆ S
    · rw [Subset.antisymm e le]
    obtain ⟨a,at',as'⟩ := not_subset.mp e
    have lt := erase_ssubset at'
    exact (ih _ lt ((card_lt_card lt).le.trans size)
      (fun x hx => mem_erase.mpr ⟨fun h => as' (h ▸ hx),le hx⟩)).trans (D.delete size a at')

theorem fix (size : S.card < s) (h : x ∈ D.F S) :
    D.F (insert x S) = D.F S := Subset.antisymm (D.adjoin size x h)
  (D.mono ((card_insert_le _ _).trans size) (subset_insert _ _))

theorem exchange (size : S.card < s) (mark : x ∈ A) (h : y ∈ D.F (insert x S))
    (out : y ∉ D.F S) : x ∈ D.F (insert y S) :=
  ((D.fibres size y).resolve_left out) (mem_filter.mpr ⟨mark,h⟩)

theorem union_fix (size : S.card + T.card ≤ s) (le : T ⊆ D.F S) :
    D.F (T ∪ S) = D.F S := by
  induction T using Finset.induction_on with
  | empty => rw [empty_union]
  | @insert a T ht ih =>
    rw [card_insert_of_notMem ht] at size
    rw [insert_subset_iff] at le
    have he := ih (by omega) le.2
    have small : (T ∪ S).card < s := by have := card_union_le T S; omega
    rw [insert_union,D.fix small (by rw [he]; exact le.1),he]

theorem substitute (size : S.card + T.card ≤ s) (le : T ⊆ D.F S) : D.F T ⊆ D.F S := by
  have cap : (T ∪ S).card ≤ s := by have := card_union_le T S; omega
  have z := D.mono cap (show T ⊆ T ∪ S from subset_union_left)
  rwa [D.union_fix size le] at z

/-- Two distinct petals intersect only at the base. -/
theorem separated (size : S.card + 1 < s) (hx : x ∈ A) (hy : y ∈ A)
    (apart : y ∉ D.F (insert x S)) :
    D.F (insert x S) ∩ D.F (insert y S) ⊆ D.F S := by
  intro z h
  obtain ⟨zx,zy⟩ := mem_inter.mp h
  by_contra out
  have lt : S.card < s := by omega
  have tx := D.exchange lt hx zx out
  have ty := D.exchange lt hy zy out
  have cap : (insert x S).card < s := (card_insert_le _ _).trans_lt size
  have cap' := (card_insert_le z S).trans_lt size
  have e := D.fix cap zx
  rw [insert_comm,D.fix cap' tx] at e
  exact apart (e ▸ ty)

def restricted (n : ℕ) (cap : n ≤ s) : ShortClosure (↥A) n where
  cl S := {a | a.val ∈ D.F (S.image Subtype.val)}
  mem := by
    intro S h a ha
    exact D.initial (card_image_le.trans (h.trans cap)) (mem_image_of_mem _ ha)
  up := by
    intro S T h le a ha
    exact D.mono (card_image_le.trans (h.trans cap)) (image_mono _ le) ha
  fix := by
    intro S h a ha
    ext x
    simp only [Set.mem_setOf_eq,image_insert] at *
    rw [D.fix (card_image_le.trans_lt (h.trans_le cap)) ha]
  swap := by
    intro S h a b z out
    simp only [Set.mem_setOf_eq,image_insert] at *
    exact D.exchange (card_image_le.trans_lt (h.trans_le cap)) a.property z out

theorem has_iff (cap : n ≤ s) {S : Finset (↥A)} {x : ↥A} (small : S.card < n) :
    (D.restricted n cap).rank.Has S x ↔ x.val ∈ D.F (S.image Subtype.val) :=
  (D.restricted n cap).rank_has small

end Stable
end QIso.Geometry
