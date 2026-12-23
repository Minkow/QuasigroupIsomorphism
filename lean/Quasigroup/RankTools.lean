import Quasigroup.PathChart
import Mathlib.Data.Finset.Image

/-!
# Ranks of labelled positions and local dependence

The ground map may identify distinct occurrences. Independence is
tested against the length of a list. Discarding a repeated value
therefore never grants an extra unit of rank.
-/
set_option autoImplicit false
namespace QIso.Geometry.Rank
open Finset
universe u v
variable {X : Type u} {Y : Type v} [DecidableEq X] [DecidableEq Y] (R : Rank X)

def pull (f : Y → X) : Rank Y where
  r S := R.r (S.image f)
  mono _ _ h := R.mono (image_mono f h)
  cap S := (R.cap _).trans card_image_le
  submod S T := by
    rw [image_union]
    exact (Nat.add_le_add_left (R.mono (image_inter_subset f S T)) _).trans (R.submod _ _)

@[simp] theorem empty : R.r ∅ = 0 := Nat.eq_zero_of_le_zero (by simpa using R.cap ∅)

theorem union_bound (S T : Finset X) : R.r (S ∪ T) ≤ R.r S + T.card := by
  have := R.submod S T
  have := R.cap T
  omega

def Has (S : Finset X) (x : X) := R.r (insert x S) = R.r S

variable {R} {S T U : Finset X} {x y : X}

theorem Has.up (h : R.Has S x) (le : S ⊆ T) : R.Has T x := R.span_mono le h

theorem member (R : Rank X) (h : x ∈ S) : R.Has S x := by
  rw [Has,insert_eq_of_mem h]

theorem contained (h : ∀ x ∈ T, R.Has S x) : R.r (T ∪ S) = R.r S := by
  induction T using Finset.induction_on with
  | empty => rw [empty_union]
  | @insert a T _ ih =>
    have eq := (h a (mem_insert_self _ _)).up (T := T ∪ S) subset_union_right
    unfold Has at eq
    rw [insert_union,eq]
    exact ih fun b hb => h b (mem_insert_of_mem hb)

theorem Has.replace (h : R.Has T x) (le : ∀ t ∈ T, R.Has S t) :
    R.Has S x := by
  have eq := contained le
  have bound := R.mono (insert_subset_insert x (show S ⊆ T ∪ S from subset_union_right))
  rw [show R.r (insert x (T ∪ S)) = _ from h.up (T := T ∪ S) subset_union_left,eq] at bound
  exact le_antisymm bound (R.mono (subset_insert _ _))

theorem Has.exchange (h : R.Has (insert y S) x) (ne : ¬ R.Has S x) :
    R.Has (insert x S) y := by
  have le := R.mono (insert_subset_insert x (subset_insert y S))
  have mx := R.one_more S y
  have mn := R.mono (subset_insert x S)
  unfold Has at *
  rw [insert_comm y x]
  omega

theorem Has.alternate (h : R.Has (insert y S) x) (k : R.Has (insert x S) y) (U : Finset X) :
    R.r (insert x (S ∪ U)) = R.r (insert y (S ∪ U)) := by
  have e := h.up (insert_subset_insert y (show S ⊆ S ∪ U from subset_union_left))
  have f := k.up (insert_subset_insert x (show S ⊆ S ∪ U from subset_union_left))
  unfold Has at *
  rw [insert_comm y x] at f
  exact f.symm.trans e

theorem fresh_of_span (R : Rank X) (h : ∀ t ∈ T, R.Has S t)
    (fresh : ¬ R.Has S x) : ¬ R.Has (T ∪ S) x := by
  intro span
  apply fresh
  apply span.replace
  intro t ht
  exact (mem_union.mp ht).elim (h t) (R.member)

theorem large {n : ℕ} (R : Rank X) {D : Finset X} (dim : n ≤ R.r D)
    (small : S.card < n) : ∃ x ∈ D, ¬ R.Has S x := by
  by_contra! all
  have h := R.mono (show D ⊆ D ∪ S from subset_union_left)
  rw [contained all] at h
  exact small.not_ge (dim.trans (h.trans (R.cap _)))

end QIso.Geometry.Rank
