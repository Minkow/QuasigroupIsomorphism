import Quasigroup.Recode
import Quasigroup.ProjectiveAxioms

/-! A single refresh allows all tests against small sets spanned by E.
Only the support of the code and E need be avoided. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Rank.Scene
open Finset
universe u
variable {X : Type u} [DecidableEq X] [Fintype X] {R : Rank X} {h r n : ℕ}
    (D : R.Scene h r n) {S E : Finset X} {c : R.Code h r} {x y : X}

theorem reader (cap : E.card ≤ volume h r n) (out : ¬D.joint.Has ∅ c) :
    ∃ d : R.Code h r, R.Adds E d.U ∧
      ∀ T : Finset X, T.card < n → R.Spans E T →
        (D.joint.Has (T.image D.point) c ↔ R.Has (d.U.toFinset ∪ T) d.pt) := by
  let F := E ∪ (c.P ∪ c.U.toFinset)
  have cost : F.card ≤ inputSize h r n := by
    have := card_union_le E (c.P ∪ c.U.toFinset)
    have := c.full
    obtain ⟨a,_,b,k⟩ := D.basic_bounds
    unfold F
    omega
  obtain ⟨d,p,free,link⟩ := D.refresh c out (E := F) subset_union_right cost
  refine ⟨d,free.weaken subset_union_left,?_⟩
  intro T size e
  have he : R.Spans F (T ∪ d.P) :=
    (e.up subset_union_left).union (R.spans_of_subset (by
      rw [p]
      exact subset_union_left.trans subset_union_right))
  rw [link.point,D.supply.on_support (free.over_span he)
    ⟨subset_union_right,Subset.refl _⟩ subset_union_left size (D.small_code d),union_comm]

theorem read_interior {V : List X} {v : X}
    (size : S.card+2 < n) (sub : insert x (insert y S) ⊆ E)
    (read : ∀ T : Finset X, T.card < n → R.Spans E T →
      (D.joint.Has (T.image D.point) c ↔ R.Has (V.toFinset ∪ T) v))
    (inside : D.joint.Interior (S.image D.point) (D.point x) (D.point y) c) :
    R.Interior (V.toFinset ∪ S) x y v := by
  have k := card_insert_le y S
  have b := card_insert_le x S
  have e := card_insert_le x (insert y S)
  have on := read (insert x (insert y S)) (by omega) (R.spans_of_subset sub)
  have left := read (insert x S) (by omega)
    (R.spans_of_subset ((insert_subset_insert x (subset_insert y S)).trans sub))
  have right := read (insert y S) (by omega)
    (R.spans_of_subset ((subset_insert _ _).trans sub))
  simp only [image_insert,union_insert] at on left right
  exact ⟨on.mp inside.on,mt left.mpr inside.first,mt right.mpr inside.second⟩

theorem original_pair (room : S.card+2 ≤ n) :
    D.joint.Apart (S.image D.point) (D.point x) (D.point y) ↔ R.Apart S x y := by
  have e := D.supply.original_has (S := S) (by omega) x
  have f := D.supply.original_has (S := insert x S)
    (by have := card_insert_le x S; omega) y
  rw [image_insert] at f
  exact ⟨fun p => ⟨mt e.mpr p.left,mt f.mpr p.right⟩,
    fun p => ⟨mt e.mp p.left,mt f.mp p.right⟩⟩

theorem original_adds {T : List X} (room : S.card + T.length ≤ n) (h : R.Adds S T) :
    D.joint.Adds (S.image D.point) (T.map D.point) := by
  have e : (T.map D.point).toFinset = T.toFinset.image D.point := by ext; simp
  have b : (T.toFinset ∪ S).card ≤ n := by
    have := card_union_le T.toFinset S
    have := T.toFinset_card_le
    omega
  rw [Adds,e,← image_union,D.supply.original_rank b,D.supply.original_rank (by omega),
    List.length_map]
  exact h

end QIso.Geometry.Rank.Scene
