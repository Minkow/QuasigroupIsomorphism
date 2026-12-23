import Quasigroup.FiniteCoordinates
import Quasigroup.MarkedScene

/-! The original and two-point direction sets. Equality of original
directions is realized by the contraction on the original ground. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Rank
open Finset Prefix
universe u
variable {X : Type u} [DecidableEq X] [Fintype X] {R : Rank X} {h r n : ℕ}

def active (R : Rank X) := univ.filter fun x => ¬R.Has ∅ x

theorem active_count {m C k : ℕ} (mass : m ≤ C^2*Fintype.card X) (gap : 2*k ≤ Fintype.card X)
    (small : tally (R.Has ∅) ≤ k) : m ≤ 2*C^2*R.active.card := by
  have e := many_outside mass gap small
  have eq : R.active.card = tally (fun t => ¬R.Has ∅ t) := by
    unfold active tally
    congr 1
    exact @filter_congr_decidable _ _ _ _ (Classical.decPred _)
  rw [eq]
  exact e

namespace Scene
variable (D : R.Scene h r n) {x y : X} {k m : ℕ}

def label (x : X) := D.joint.direction ∅ (D.point x)
def originalsSet := R.active.image D.label
def sources (z : Set (R.Code h r)) := R.active.filter fun x => D.label x = z

def pairSet :=
  letI := Fintype.ofFinite (R.Code h r)
  (univ.filter D.OnPair).image (D.joint.direction ∅)

theorem label_test : D.label x = D.label y ↔ R.Link ∅ x y := by
  have e (a b : X) : D.joint.Has (insert (D.point a) ∅) (D.point b) ↔ R.Has (insert a ∅) b := by
    have n' := D.ranks
    simpa using D.supply.original_has (S := {a}) (by rw [card_singleton]; omega) b
  rw [label,label,direction_iff]
  exact ⟨fun p => ⟨(e _ _).mp p.xy,(e _ _).mp p.yx⟩,
    fun p => ⟨(e _ _).mpr p.xy,(e _ _).mpr p.yx⟩⟩

theorem original_subset : D.originalsSet ⊆ D.pairSet := by
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  letI := Fintype.ofFinite (R.Code h r)
  unfold pairSet
  exact mem_image.mpr ⟨D.point x,mem_filter.mpr ⟨mem_univ _,{x},by simp,
    D.contains (mem_singleton_self _) (mem_filter.mp hx).2⟩,rfl⟩

theorem originals_upper : D.originalsSet.card ≤ Fintype.card X :=
  card_image_le.trans ((card_le_card (subset_univ _)).trans_eq card_univ)

theorem originals_lower (cap : ∀ z, (D.sources z).card ≤ k) :
    R.active.card ≤ D.originalsSet.card*k := by
  have cover : R.active ⊆ D.originalsSet.biUnion D.sources := fun x hx =>
    mem_biUnion.mpr ⟨D.label x,mem_image_of_mem _ hx,mem_filter.mpr ⟨hx,rfl⟩⟩
  exact (card_le_card cover).trans (card_biUnion_le_card_mul _ _ _ (fun z _ => cap z))

theorem all_pairs (bound : ∀ Z : Finset (R.Code h r), (∀ c ∈ Z, D.OnPair c) →
    Set.InjOn (D.joint.direction ∅) ↑Z → Z.card ≤ m) : D.pairSet.card ≤ m := by
  letI := Fintype.ofFinite (R.Code h r)
  let A := univ.filter D.OnPair
  have onto : Set.SurjOn (D.joint.direction ∅) ↑A ↑D.pairSet := by
    unfold pairSet
    rw [coe_image]
    exact Set.Subset.rfl
  obtain ⟨U,sub,inj,eq⟩ := exists_subset_injOn_image_eq_of_surjOn _ _ onto
  rw [← eq,card_image_iff.mpr inj]
  exact bound U (fun _ h => (mem_filter.mp (sub h)).2) inj

end Scene
end QIso.Geometry.Rank
