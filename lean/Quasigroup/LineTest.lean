import Quasigroup.PairBudget
import Quasigroup.ComponentPrefix

/-! Relate the long-line predicate on the uncontracted component
to the fans seen with a fixed contraction. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Rank
open Finset Prefix
universe u v
variable {X : Type u} [DecidableEq X] {R : Rank X} {B S E : Finset X}
    {x y : X} {h l r n K M : ℕ} {L U : List X} {u : Fin l → X}

@[simp] theorem cut_fan :
    (R.cut B).Fan S x y u ↔ R.Fan (S ∪ B) x y u := by
  exact ⟨fun z => ⟨fun i => cut_interior.mp (z.inner i),
    fun i j ne => cut_apart.mp (z.apart i j ne)⟩,
    fun z => ⟨fun i => cut_interior.mpr (z.inner i),
      fun i j ne => cut_apart.mpr (z.apart i j ne)⟩⟩

def Long (R : Rank X) (x y : X) (l : ℕ) (L : List X) :=
  R.Adds ∅ L ∧ R.Apart L.toFinset x y ∧ ∃ u : Fin l → X, R.Fan L.toFinset x y u

theorem extend_fan [Fintype X] (sub : S ⊆ E) (xe : x ∈ E) (ye : y ∈ E)
    (len : L.length ≤ h) (add : R.Adds E L) (fan : R.Fan (L.toFinset ∪ S) x y u)
    (room : E.card+h ≤ R.r univ) :
    ∃ T : List X, T.length = h ∧ R.Adds E T ∧ R.Fan (T.toFinset ∪ S) x y u := by
  have cap := card_union_le L.toFinset E
  have := L.toFinset_card_le
  obtain ⟨V,size,free,_⟩ := R.choose_list univ (L.toFinset ∪ E) (h-L.length) (by omega)
  refine ⟨V ++ L,by rw [List.length_append]; omega,add.merge free,?_⟩
  rw [List.toFinset_append,union_assoc]
  exact fan.adds free (R.spans_of_subset (union_subset_union (Subset.refl _) sub))
    (R.member (mem_union_right _ xe)) (R.member (mem_union_right _ ye))

theorem Wide.exact_length [Fintype X] (wide : R.Wide h K M l)
    (sub : S ⊆ E) (xe : x ∈ E) (ye : y ∈ E) (xy : R.Apart S x y)
    (budget : S.card+h ≤ K) (cap : E.card ≤ M) (room : E.card+h ≤ R.r univ) :
    ∃ (T : List X) (u : Fin l → X), T.length = h ∧ R.Adds E T ∧ R.Fan (T.toFinset ∪ S) x y u := by
  obtain ⟨L,u,len,g,q⟩ := wide S E sub budget cap x xe y ye xy
  obtain ⟨T,a,b,c⟩ := extend_fan sub xe ye len g q room
  exact ⟨T,u,a,b,c⟩

def start (S B : Finset X) := S.toList ++ B.toList

omit [DecidableEq X] in
@[simp] theorem start_size (S B : Finset X) : (start S B).length = S.card+B.card := by
  simp [start]

@[simp] theorem start_base (S B : Finset X) : (start S B).toFinset = S ∪ B := by
  simp [start]

theorem start_free (base : R.r B = B.card) (f : (R.cut B).r S = S.card) :
    R.Adds ∅ (start S B) := by
  rw [Adds,start_base,start_size,union_empty,empty,add_zero,← cut_rank,f,base]

theorem long_after (base : R.r B = B.card) (f : (R.cut B).r S = S.card)
    (sub : S ⊆ E) (xe : x ∈ E) (ye : y ∈ E) (pair : (R.cut B).Apart S x y)
    (g : (R.cut B).Adds E L) (fan : (R.cut B).Fan (L.toFinset ∪ S) x y u) :
    R.Long x y l (L ++ start S B) ∧ R.Adds ((start S B).toFinset ∪ {x,y}) L := by
  have z := (cut_adds ..).mp g
  have e := pair.adds g ((R.cut B).spans_of_subset sub)
    ((R.cut B).member xe) ((R.cut B).member ye)
  have a : S ∪ B ⊆ E ∪ B := union_subset_union sub (Subset.refl _)
  refine ⟨⟨(start_free base f).merge ?_,?_,u,?_⟩,?_⟩
  · rw [start_base,union_empty]
    exact z.weaken a
  · rw [List.toFinset_append,start_base,← union_assoc]
    exact cut_apart.mp e
  · rw [List.toFinset_append,start_base,← union_assoc]
    exact cut_fan.mp fan
  rw [start_base]
  exact z.weaken (union_subset a ((insert_subset xe (singleton_subset_iff.mpr ye)).trans
    subset_union_left))

theorem block_from_long {t : Fin h → X}
    (long : R.Long x y l ((List.ofFn t).reverse ++ start S B))
    (add : R.Adds (E ∪ B) (List.ofFn t)) : (R.cut B).Block S E x y l t := by
  obtain ⟨_,_,u,fan⟩ := long
  refine ⟨(cut_adds ..).mpr add,u,cut_fan.mpr ?_⟩
  rwa [List.toFinset_append,List.toFinset_reverse,start_base,← union_assoc] at fan

end QIso.Geometry.Rank
