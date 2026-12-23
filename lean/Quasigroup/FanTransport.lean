import Quasigroup.LineSize

/-! Transport a fan between contractions. A contraction may be
enlarged as long as both endpoints remain independent. -/
set_option autoImplicit false
namespace QIso.Geometry.Rank
open Finset
universe u
variable {X : Type u} [DecidableEq X] {R : Rank X} {S T E : Finset X}
    {x y z : X} {l : ℕ} {L : List X} {u : Fin l → X}

theorem adds_pair : R.Adds S [x,y] ↔ R.Apart S x y := by
  rw [adds_cons,adds_one]
  simp only [List.toFinset_cons,List.toFinset_nil,insert_union,empty_union]
  exact ⟨fun e => Apart.symm ⟨e.1,e.2⟩,fun e => ⟨e.symm.left,e.symm.right⟩⟩

theorem Apart.adjoin_free (p : R.Apart S x y) (free : R.r S = S.card) :
    R.r (insert x (insert y S)) = (insert x (insert y S)).card := by
  apply le_antisymm (R.cap _)
  rw [p.symm.rank,free]
  have := card_insert_le y S
  have := card_insert_le x (insert y S)
  omega

theorem Apart.over_pair (p : R.Apart (L.toFinset ∪ S) x y) (free : R.Adds S L) :
    R.Adds (insert x (insert y S)) L := by
  have h := (free.merge (adds_pair.mpr p)).before
  simpa [insert_union] using h

theorem Apart.spanned (p : R.Apart S x y) (e : R.Spans S T) : R.Apart T x y :=
  ⟨fun h => p.left (h.replace e),fun h => p.right (h.replace (e.adjoin x))⟩

theorem Interior.same_span (inside : R.Interior S x y z)
    (le : R.Spans S T) (ge : R.Spans T S) : R.Interior T x y z :=
  ⟨inside.on.replace ((ge.adjoin y).adjoin x),fun h => inside.first (h.replace (le.adjoin x)),
    fun h => inside.second (h.replace (le.adjoin y))⟩

theorem Fan.same_span (fan : R.Fan S x y u) (le : R.Spans S T) (ge : R.Spans T S) :
    R.Fan T x y u :=
  ⟨fun i => (fan.inner i).same_span le ge,fun i j ne => (fan.apart i j ne).spanned le⟩

/-- No basis of T needs to be recorded in a line witness. -/
theorem Fan.transport (fan : R.Fan S x y u) (sub : S ⊆ T) (p : R.Apart T x y) :
    R.Fan T x y u := by
  obtain ⟨L,h,free,span,_⟩ := R.list_basis S T
  have back := R.spans_of_subset (union_subset h sub)
  have full := (p.spanned back).over_pair free
  exact (fan.adds full (R.spans_of_subset ((subset_insert _ _).trans (subset_insert _ _)))
    (R.member (mem_insert_self _ _)) (R.member (mem_insert_of_mem (mem_insert_self _ _)))).same_span
      span back

theorem Interior.transport (inside : R.Interior S x y z) (sub : S ⊆ T) (p : R.Apart T x y) :
    R.Interior T x y z := by
  have g : R.Fan S x y (fun _ : Fin 1 => z) :=
    ⟨fun _ => inside,fun i j ne => (ne (Subsingleton.elim i j)).elim⟩
  exact (g.transport sub p).inner 0

theorem independent_basis (R : Rank X) (S T : Finset X) (free : R.r S = S.card) :
    ∃ B : Finset X, S ⊆ B ∧ B ⊆ T ∪ S ∧ R.r B = B.card ∧ R.Spans B (T ∪ S) := by
  obtain ⟨L,h,g,span,_⟩ := R.list_basis S T
  refine ⟨L.toFinset ∪ S,subset_union_right,union_subset_union h (Subset.refl _),
    le_antisymm (R.cap _) ?_,span.union (R.spans_of_subset subset_union_right)⟩
  exact (card_union_le _ _).trans ((Nat.add_le_add L.toFinset_card_le free.symm.le).trans_eq
    (show R.r (L.toFinset ∪ S) = _ from g).symm)

def Thick (R : Rank X) (S : Finset X) (l : ℕ) :=
  ∃ (x y : X) (u : Fin l → X), R.Apart S x y ∧ R.Fan S x y u

def FreshPairs (R : Rank X) (b d : ℕ) :=
  ∀ B : Finset X, R.r B = B.card → B.card ≤ b → ∀ k, R.Thick B k →
    ∀ E : Finset X, B ⊆ E → E.card+2 ≤ d →
    ∃ (x y : X) (u : Fin k → X), R.Apart E x y ∧ R.Fan B x y u

end QIso.Geometry.Rank
