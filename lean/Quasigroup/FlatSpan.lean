import Quasigroup.FreshList
import Quasigroup.LineCount

/-! Passing a rank, a fresh list and span tests through a contraction. -/
set_option autoImplicit false
namespace QIso.Geometry.Rank
open Finset
universe u
variable {X : Type u} [DecidableEq X] {R : Rank X} {S T U W : Finset X} {a b : X}
    {L V : List X}

def Spans (R : Rank X) (S T : Finset X) : Prop := ∀ x ∈ T, R.Has S x

theorem spans_of_subset (R : Rank X) (le : T ⊆ S) : R.Spans S T :=
  fun _ hx => R.member (le hx)

theorem spans_iff : R.Spans S T ↔ R.r (T ∪ S) = R.r S := by
  refine ⟨contained,?_⟩
  intro eq x hx
  exact le_antisymm ((R.mono (insert_subset (mem_union_left _ hx) subset_union_right)).trans_eq eq)
    (R.mono (subset_insert _ _))

theorem Spans.up (h : R.Spans T U) (le : T ⊆ S) : R.Spans S U :=
  fun x hx => (h x hx).up le

theorem Spans.down (h : R.Spans S T) (le : U ⊆ T) : R.Spans S U := fun x hx => h x (le hx)

theorem Spans.trans (h : R.Spans S T) (k : R.Spans T U) : R.Spans S U :=
  fun x hx => (k x hx).replace h

theorem Spans.union (h : R.Spans S T) (k : R.Spans S U) : R.Spans S (T ∪ U) :=
  fun x hx => (mem_union.mp hx).elim (h x) (k x)

theorem Spans.with_point (h : R.Spans S T) (k : R.Has S a) : R.Spans S (insert a T) := by
  intro x hx
  rcases mem_insert.mp hx with rfl|e
  · exact k
  · exact h x e

theorem Spans.bound (h : R.Spans S T) : R.r T ≤ R.r S :=
  (R.mono subset_union_left).trans_eq (contained h)

theorem Spans.same (h : R.Spans S T) (k : R.Spans T S) : R.r S = R.r T :=
  le_antisymm k.bound h.bound

theorem Spans.both (h : R.Spans S T) (k : R.Spans U W) : R.Spans (S ∪ U) (T ∪ W) :=
  (h.up subset_union_left).union (k.up subset_union_right)

theorem Spans.adjoin (h : R.Spans S T) (x : X) : R.Spans (insert x S) (insert x T) :=
  (h.up (subset_insert _ _)).with_point (R.member (mem_insert_self _ _))

theorem Adds.over_span (h : R.Adds S L) (span : R.Spans S T) : R.Adds T L := by
  have he : R.Adds (T ∪ S) L := by
    rw [Adds,contained span,show L.toFinset ∪ (T ∪ S) = T ∪ (L.toFinset ∪ S) by ac_rfl,
      contained (span.up (show S ⊆ L.toFinset ∪ S from subset_union_right))]
    exact h
  exact he.weaken subset_union_left

theorem Adds.persist (h : R.Adds S L) (sub : R.Spans S T) (z : R.Has S a) :
    R.Has (L.toFinset ∪ T) a ↔ R.Has T a := by
  have u := h.over_span sub
  have w := h.over_span (sub.with_point z)
  unfold Adds at u w
  rw [union_insert] at w
  rw [Has,Has,w,u]
  omega

theorem clear (h : ¬ R.Has S b) (sub : R.Spans S T) (ha : R.Has S a) :
    R.Has (insert b T) a ↔ R.Has T a := by
  simpa using (adds_one.mpr h).persist sub ha

theorem Adds.after (h : R.Adds S (L ++ V)) : R.Adds (V.toFinset ∪ S) L :=
  (adds_append.mp h).2

theorem Adds.before (h : R.Adds S (L ++ V)) : R.Adds (L.toFinset ∪ S) V :=
  h.swap.after

theorem Adds.head_keep (h : R.Adds S (a::L)) : ¬ R.Has S a :=
  fun t => h.first (t.up subset_union_right)

theorem Adds.adjoin (h : R.Adds S L) (e : ¬ R.Has (L.toFinset ∪ S) a) :
    R.Adds S (a::L) := adds_cons.mpr ⟨h,e⟩

theorem opposite (ha : ¬R.Has S a) (hb : ¬R.Has (insert a S) b) :
    ¬R.Has (insert b S) a := by
  intro h
  exact hb (h.exchange ha)

theorem uninsert (h : ¬R.Has (insert a S) b) : ¬R.Has S b :=
  fun e => h (e.up (subset_insert _ _))

theorem gain (h : ¬ R.Has S a) : R.r (insert a S) = R.r S + 1 := by
  have := R.mono (subset_insert a S)
  have := R.one_more S a
  unfold Has at h
  omega

end QIso.Geometry.Rank
