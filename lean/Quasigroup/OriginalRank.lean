import Quasigroup.SimpleDirections

/-! The original nonloop directions retain the full truncated
rank. Every family of k of them lifts to at most k input elements. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Rank.Scene
open Finset
universe u
variable {X : Type u} [DecidableEq X] [Fintype X] {R : Rank X} {h r n : ℕ}
    (D : R.Scene h r n) {S : Finset D.joint.Dot}

def roots : Finset D.joint.Dot := univ.filter fun a => a.val ∈ D.originalsSet

theorem original_nonzero {x : X} (h : ¬R.Has ∅ x) : ¬D.joint.Has ∅ (D.point x) :=
  (D.contains (mem_singleton_self _) h).1

theorem roots_image : D.roots.image Dot.val = D.originalsSet := by
  apply Subset.antisymm
  · intro z hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    exact (mem_filter.mp ha).2
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  let a := D.joint.dot _ (D.original_nonzero (mem_filter.mp hx).2)
  exact mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,mem_image_of_mem D.label hx⟩,rfl⟩

theorem roots_card : D.roots.card = D.originalsSet.card := by
  rw [← D.roots_image,card_image_of_injective _ Dot.val_inj]

theorem lift_roots (sub : S ⊆ D.roots) :
    ∃ P : Finset X, P.card ≤ S.card ∧ ∀ a ∈ S, D.InFlat P a.repr := by
  haveI := D.inhabited_ground
  have get (a : D.joint.Dot) (ha : a ∈ S) : ∃ x, D.joint.Link ∅ (D.point x) a.repr := by
    obtain ⟨x,_,e⟩ := mem_image.mp (mem_filter.mp (sub ha)).2
    exact ⟨x,direction_iff.mp (e.trans a.exact_label.symm)⟩
  choose! u e using get
  refine ⟨S.image u,card_image_le,fun a ha => ⟨a.live,?_⟩⟩
  exact (e a ha).xy.up (singleton_subset_iff.mpr
    (mem_image_of_mem D.point (mem_image_of_mem u ha)))

theorem rank_below {P : Finset X} (size : P.card ≤ n) (on : ∀ a ∈ S, D.InFlat P a.repr) :
    D.joint.simpleRank.r S ≤ R.r P := by
  have span : D.joint.Spans (P.image D.point) (S.image Dot.repr) := by
    intro c hc
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hc
    exact (on a ha).2
  exact span.bound.trans_eq (D.supply.original_rank size)

theorem spans_input (P : Finset X) :
    D.joint.Spans (D.roots.image Dot.repr) (P.image D.point) := by
  intro c hc
  obtain ⟨x,_,rfl⟩ := mem_image.mp hc
  by_cases h : R.Has ∅ x
  · have e := (D.supply.original_has (S := ∅) (by have := D.ranks; simp; omega) x).mpr h
    rw [image_empty] at e
    exact e.up (empty_subset _)
  let a := D.joint.dot _ (D.original_nonzero h)
  have ha : a ∈ D.roots :=
    mem_filter.mpr ⟨mem_univ _,mem_image_of_mem D.label (mem_filter.mpr ⟨mem_univ x,h⟩)⟩
  exact (D.joint.dot_link (D.original_nonzero h)).yx.up
    (singleton_subset_iff.mpr (mem_image_of_mem Dot.repr ha))

include D in
theorem input_room : n ≤ R.r univ := by
  have h' : n+1 ≤ volume h r n :=
    Nat.le_mul_of_pos_right _ (D.support.trans D.basic_bounds.1)
  have := D.capacity
  have := D.room
  omega

theorem root_rank : n ≤ D.joint.simpleRank.r D.roots := by
  obtain ⟨V,hv,a,_⟩ := R.choose_list univ ∅ n (by simpa using D.input_room)
  have h := (D.spans_input V.toFinset).bound
  rw [D.supply.original_rank (V.toFinset_card_le.trans_eq hv)] at h
  simp only [Adds,union_empty,empty,add_zero,hv] at a
  exact a.ge.trans h

end QIso.Geometry.Rank.Scene
