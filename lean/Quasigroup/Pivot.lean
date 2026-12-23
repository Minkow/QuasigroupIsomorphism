import Quasigroup.RankComparison

/-! Pivot selection and separation inside a matroid flat. The rank of
the support can be larger than the local coordinate dimension. -/
set_option autoImplicit false
namespace QIso.Geometry.Rank
open Finset
universe u
variable {X : Type u} [DecidableEq X] {R : Rank X} {B S : Finset X} {x y a b : X} {k : ℕ}

theorem omit_one (base : R.r S = k+1) (fill : R.r (B ∪ S) = B.card+k) :
    ∃ x ∈ B, R.r (B.erase x ∪ S) = B.card+k := by
  obtain ⟨L,sub,add,_,len⟩ := R.list_basis S B
  have total := R.cut_rank S B
  have := L.toFinset_card_le
  obtain ⟨x,hx,e⟩ := exists_mem_notMem_of_card_lt_card (s := L.toFinset) (t := B) (by omega)
  have inc : L.toFinset ⊆ B.erase x :=
    fun _ h => mem_erase.mpr ⟨fun eq => e (eq ▸ h),sub h⟩
  have := R.mono (union_subset_union inc (Subset.refl S))
  have := R.mono (union_subset_union (erase_subset x B) (Subset.refl S))
  unfold Adds at add
  exact ⟨x,hx,by omega⟩

theorem pivot_exists (base : R.r B = B.card) (live : ¬R.Has ∅ a) (inside : R.Has B a) :
    ∃ x ∈ B, ¬ R.Has (B.erase x) a := by
  obtain ⟨x,inB,rank⟩ := omit_one (k := 0) (unit_rank live) (B := B)
    (by rw [union_singleton,show R.r (insert a B) = R.r B from inside,base,add_zero])
  rw [union_singleton] at rank
  have := R.cap (B.erase x)
  have := card_lt_card (erase_ssubset inB)
  refine ⟨x,inB,?_⟩
  unfold Has
  omega

theorem erase_rank (base : R.r B = B.card) (hx : x ∈ B) :
    R.r (B.erase x) = (B.erase x).card := by
  have step := R.one_more (B.erase x) x
  rw [insert_erase hx] at step
  have := R.cap (B.erase x)
  have := card_lt_card (erase_ssubset hx)
  omega

/-- A single coordinate distinguishes two independent vectors with
the same pivot. This proof includes a support of size one. -/
theorem pivot_separates (base : R.r B = B.card) (hx : x ∈ B)
    (pair : R.Apart ∅ a b) (ha : R.Has B a) (hb : R.Has B b)
    (pivot : ¬R.Has (B.erase x) a) :
    ∃ y ∈ B.erase x, R.Apart ((B.erase x).erase y) a b := by
  have half := erase_rank base hx
  have size : (B.erase x).card + 1 = B.card := by
    have := card_erase_of_mem hx
    have := card_pos.mpr ⟨x,hx⟩
    omega
  have rank : R.r {b,a} = 1+1 := by simpa using pair.rank
  have total : R.r (B.erase x ∪ {b,a}) = (B.erase x).card+1 := by
    rw [union_insert,union_singleton]
    apply le_antisymm
    · exact (((R.spans_of_subset (erase_subset x B)).with_point ha).with_point hb).bound.trans_eq
        (base.trans size.symm)
    · rw [← half,← gain pivot]
      exact R.mono (subset_insert _ _)
  obtain ⟨y,hy,res⟩ := omit_one rank total
  rw [union_insert,union_singleton] at res
  have := card_erase_of_mem hy
  have := card_pos.mpr ⟨y,hy⟩
  refine ⟨y,hy,apart_iff.mpr ?_⟩
  rw [erase_rank half hy]
  omega

theorem expose_pair (base : R.r B = B.card) (hx : x ∈ B) (hy : y ∈ B.erase x) :
    R.Apart ((B.erase x).erase y) x y := by
  apply Apart.symm
  rw [apart_iff,insert_erase hy,insert_erase hx,base,erase_rank (erase_rank base hx) hy]
  have := card_lt_card (erase_ssubset hy)
  rw [card_erase_of_mem hy,card_erase_of_mem hx]
  have := card_erase_of_mem hx
  omega

end QIso.Geometry.Rank
