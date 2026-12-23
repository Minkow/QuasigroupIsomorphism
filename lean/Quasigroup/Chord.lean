import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Order.Monotone.Basic

/-!
# The common-chord argument (§5)

The ground set consists of *occurrences*. Two distinct edge occurrences
may carry the same direction, in which case they are parallel for the
rank function. We use rank submodularity, with no global coordinatization.
-/
set_option autoImplicit false
namespace QIso.Geometry
open Finset
universe u

structure Rank (α : Type u) [DecidableEq α] where
  r : Finset α → ℕ
  mono : Monotone r
  cap : ∀ S, r S ≤ S.card
  submod : ∀ S T, r (S ∪ T) + r (S ∩ T) ≤ r S + r T

namespace Rank
variable {α : Type u} [DecidableEq α] (R : Rank α)

theorem one_more (S : Finset α) (e : α) :
    R.r (insert e S) ≤ R.r S + 1 := by
  have h := R.submod {e} S
  rw [singleton_union] at h
  have hc := R.cap {e}
  rw [card_singleton] at hc
  omega

/-- A spanned point stays spanned when more data are supplied. -/
theorem extend {S T U : Finset α} (hst : S ⊆ T) (hu : S ⊆ U)
    (he : R.r U = R.r S) : R.r (U ∪ T) = R.r T := by
  have h1 := R.submod U T
  have h2 := R.mono (show S ⊆ U ∩ T from subset_inter hu hst)
  have h3 := R.mono (show T ⊆ U ∪ T from subset_union_right)
  omega

theorem span_mono {S T : Finset α} {e : α} (hst : S ⊆ T)
    (he : R.r (insert e S) = R.r S) : R.r (insert e T) = R.r T := by
  have h := R.extend hst (subset_insert e S) he
  rwa [insert_union, union_eq_right.mpr hst] at h

/-- Recovering a fresh vertex t using an edge proves the edge contributes
one unit of rank, even if the recovery needs extra side information D. -/
theorem fresh_edge {T D : Finset α} {e t : α} (ht : T ⊆ D)
    (fresh : R.r D < R.r (insert t D))
    (recover : R.r (insert t (insert e D)) = R.r (insert e D)) :
    R.r (insert e T) = R.r T + 1 := by
  have h1 := R.mono (show insert t D ⊆ insert t (insert e D)
    from insert_subset_insert t (subset_insert e D))
  have h2 := R.one_more T e
  have h3 := R.mono (show T ⊆ insert e T from subset_insert _ _)
  by_contra hn
  have h4 : R.r (insert e T) = R.r T := by omega
  have := R.span_mono ht h4
  omega

/-- Nonempty subforests have an edge whose private vertex is absent
from the other data. The background may contain the other path and
the chord. -/
def CanPeel (E B : Finset α) : Prop :=
  ∀ U ⊆ E, U.Nonempty → ∃ e ∈ U, ∃ t D, U.erase e ∪ B ⊆ D ∧
    R.r D < R.r (insert t D) ∧
    R.r (insert t (insert e D)) = R.r (insert e D)

theorem peel (E B : Finset α) (can : R.CanPeel E B) :
    R.r (E ∪ B) = E.card + R.r B := by
  induction E using Finset.strongInductionOn with
  | _ E ih =>
    by_cases h : E.Nonempty
    · obtain ⟨e, he, t, D, sub, fresh, recov⟩ := can E (Subset.refl _) h
      have h1 := R.fresh_edge sub fresh recov
      rw [← insert_union, insert_erase he] at h1
      have h2 := ih (E.erase e) (erase_ssubset he)
        (fun U hu => can U (hu.trans (erase_subset _ _)))
      have h3 := card_erase_of_mem he
      have h4 := card_pos.mpr h
      omega
    · rw [not_nonempty_iff_eq_empty.mp h]
      simp

/-- If P together with the chord is dependent, and the path and the
broken path with the chord are independent, the two sets span the same
flat. These are precisely the two deletions used from the circuit. -/
theorem swap_chord (P Q : Finset α) (b e : α) (he : e ∈ P) (hb : b ∉ P)
    (path : R.r P = P.card)
    (broken : R.r (insert b (P.erase e)) = P.card)
    (dep : R.r (insert b P) < (insert b P).card) :
    R.r (P ∪ Q) = R.r (P.erase e ∪ insert b Q) := by
  rw [card_insert_of_notMem hb] at dep
  have hP : R.r (insert b P) = R.r P := by
    have := R.mono (subset_insert b P)
    omega
  have hB : R.r (insert e (insert b (P.erase e))) = R.r (insert b (P.erase e)) := by
    rw [insert_comm, insert_erase he, hP, broken, path]
  have h1 := R.span_mono (show P ⊆ P ∪ Q from subset_union_left) hP
  have h2 := R.span_mono (show insert b (P.erase e) ⊆ insert b (P.erase e) ∪ Q
    from subset_union_left) hB
  rw [← insert_union, insert_comm, insert_erase he, insert_union, insert_union, h1] at h2
  rw [union_insert]
  exact h2

/-- Rank identity for the two paths. Neither path is required to have
more than one edge. Cardinalities count labelled edge occurrences. -/
theorem common_chord (P Q : Finset α) (b e : α) (he : e ∈ P) (hb : b ∉ P)
    (path : R.r P = P.card)
    (broken : R.r (insert b (P.erase e)) = P.card)
    (dep : R.r (insert b P) < (insert b P).card)
    (can : R.CanPeel (P.erase e) (insert b Q)) :
    R.r (P ∪ Q) = P.card - 1 + R.r (insert b Q) := by
  rw [R.swap_chord P Q b e he hb path broken dep, R.peel _ _ can, card_erase_of_mem he]

theorem cancel (P Q : Finset α) (b e : α) (he : e ∈ P) (hb : b ∉ P)
    (path : R.r P = P.card)
    (broken : R.r (insert b (P.erase e)) = P.card)
    (dep : R.r (insert b P) < (insert b P).card)
    (can : R.CanPeel (P.erase e) (insert b Q)) :
    R.r (P ∪ Q) < P.card + Q.card ↔ R.r (insert b Q) < Q.card + 1 := by
  rw [R.common_chord P Q b e he hb path broken dep can]
  have := card_pos.mpr (show P.Nonempty from ⟨e, he⟩)
  omega

end Rank
end QIso.Geometry
