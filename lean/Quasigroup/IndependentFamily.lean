import Quasigroup.RankTools
import Mathlib.Data.Finset.Powerset

/-! Finite rank from hereditary independence and augmentation.
To prove submodularity extend a basis of the intersection directly to
a basis of the union, then count its two restrictions. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry
open Finset
universe u
variable {A : Type u} [DecidableEq A]

structure Family (A : Type u) [DecidableEq A] where
  ind : Finset A → Prop
  empty : ind ∅
  down : ∀ {S T}, ind T → S ⊆ T → ind S
  augment : ∀ {S T}, ind S → ind T → S.card < T.card → ∃ t ∈ T, t ∉ S ∧ ind (insert t S)

namespace Family
variable (F : Family A) {I S T : Finset A}

def number (S : Finset A) := (S.powerset.filter F.ind).sup card

theorem upper (h : F.ind I) (hs : I ⊆ S) : I.card ≤ F.number S :=
  le_sup (f := card) (mem_filter.mpr ⟨mem_powerset.mpr hs,h⟩)

theorem grow (h : F.ind I) (hs : I ⊆ S) :
    ∃ B, I ⊆ B ∧ B ⊆ S ∧ F.ind B ∧ B.card = F.number S := by
  let E := S.powerset.filter (fun B => F.ind B ∧ I ⊆ B)
  obtain ⟨B,he,maximal⟩ := exists_max_image E card
    ⟨I,mem_filter.mpr ⟨mem_powerset.mpr hs,h,Subset.refl _⟩⟩
  obtain ⟨bs,ind,hb⟩ := mem_filter.mp he
  have sub := mem_powerset.mp bs
  refine ⟨B,hb,sub,ind,le_antisymm (F.upper ind sub) ?_⟩
  unfold number
  apply Finset.sup_le
  intro U hu
  obtain ⟨us,ui⟩ := mem_filter.mp hu
  by_contra! larger
  obtain ⟨t,ht,out,good⟩ := F.augment ind ui larger
  have le := maximal (insert t B) (mem_filter.mpr
    ⟨mem_powerset.mpr (insert_subset (mem_powerset.mp us ht) sub),good,
      hb.trans (subset_insert _ _)⟩)
  rw [card_insert_of_notMem out] at le
  omega

theorem basis (S : Finset A) : ∃ B ⊆ S, F.ind B ∧ B.card = F.number S := by
  obtain ⟨B,_,h⟩ := F.grow F.empty (empty_subset S)
  exact ⟨B,h⟩

theorem monotone : Monotone F.number := by
  intro S T h
  obtain ⟨B,bs,ind,e⟩ := F.basis S
  rw [← e]
  exact F.upper ind (bs.trans h)

theorem bound (S : Finset A) : F.number S ≤ S.card := by
  obtain ⟨B,bs,_,e⟩ := F.basis S
  exact e.symm.le.trans (card_le_card bs)

theorem submod (S T : Finset A) :
    F.number (S ∪ T) + F.number (S ∩ T) ≤ F.number S + F.number T := by
  obtain ⟨I,inc,ii,ni⟩ := F.basis (S ∩ T)
  obtain ⟨B,hb,sub,bi,nb⟩ := F.grow ii
    (inc.trans (inter_subset_left.trans (show S ⊆ S ∪ T from subset_union_left)))
  have low : I ⊆ (B ∩ S) ∩ (B ∩ T) :=
    subset_inter (subset_inter hb (inc.trans inter_subset_left))
      (subset_inter hb (inc.trans inter_subset_right))
  have e := card_union_add_card_inter (B ∩ S) (B ∩ T)
  rw [← inter_union_distrib_left,inter_eq_left.mpr sub] at e
  have h₁ := F.upper (F.down bi (show B ∩ S ⊆ B from inter_subset_left)) inter_subset_right
  have h₂ := F.upper (F.down bi (show B ∩ T ⊆ B from inter_subset_left)) inter_subset_right
  have := card_le_card low
  omega

def rank : Rank A := ⟨F.number,F.monotone,F.bound,F.submod⟩

theorem ind_iff : F.ind S ↔ F.rank.r S = S.card := by
  constructor
  · exact fun h => le_antisymm (F.bound S) (F.upper h (Subset.refl _))
  · intro h
    obtain ⟨B,bs,bi,e⟩ := F.basis S
    rw [← eq_of_subset_of_card_le bs (e.trans h).ge]
    exact bi

end Family
end QIso.Geometry
