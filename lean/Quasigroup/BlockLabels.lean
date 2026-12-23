import Quasigroup.LastPartition

/-! Label a class by its actual set of points. This representation
supports a direct membership test and an explicit list of classes. -/
set_option autoImplicit false
namespace QIso.Soluble
open Short Schreier Finset
universe u v w
variable {G : Type u} [Group G] {X : Type v} [MulAction G X]
variable [DecidableEq X] {S : List G} {D : Finset X} {R : Finset (X × X)}

def piece (D : Finset X) (R : Finset (X × X)) (x : X) :=
  D.filter fun y => (x,y) ∈ R

def blocks (D : Finset X) (R : Finset (X × X)) := D.image (piece D R)

abbrev Label (D : Finset X) (R : Finset (X × X)) := ↥(blocks D R)

def label (R : Finset (X × X)) (x : ↥D) : Label D R :=
  ⟨piece D R x,mem_image_of_mem _ x.property⟩

theorem represented (B : Label D R) : ∃ x : ↥D, label R x = B := by
  obtain ⟨x,h,e⟩ := mem_image.mp B.property
  exact ⟨⟨x,h⟩,Subtype.ext e⟩

namespace Partition
variable (part : Partition S D R)
include part

theorem belongs {x y : X} : y ∈ piece D R x ↔ (x,y) ∈ R :=
  ⟨fun h => (mem_filter.mp h).2,fun m => mem_filter.mpr ⟨part.right m,m⟩⟩

theorem same (x y : ↥D) : label R x = label R y ↔ (x.val,y.val) ∈ R := by
  constructor
  · intro e
    apply part.belongs.mp
    change y.val ∈ (label R x).val
    rw [e]
    exact part.belongs.mpr (part.refl _ y.property)
  intro h
  apply Subtype.ext
  ext z
  change z ∈ piece D R x ↔ z ∈ piece D R y
  rw [part.belongs,part.belongs]
  exact ⟨part.trans (part.sym h),part.trans h⟩

theorem fiber (x : ↥D) (B : Label D R) : x.val ∈ B.val ↔ label R x = B := by
  obtain ⟨y,rfl⟩ := represented B
  change x.val ∈ piece D R y ↔ _
  rw [part.belongs,part.same]
  exact ⟨part.sym,part.sym⟩

theorem block_nonempty (B : Label D R) : B.val.Nonempty := by
  obtain ⟨x,rfl⟩ := represented B
  exact ⟨x.val,(part.fiber x _).mpr rfl⟩

theorem blocks_disjoint :
    (blocks D R : Set (Finset X)).PairwiseDisjoint (fun t => t) := by
  intro a ha b hb ne
  apply Finset.disjoint_left.mpr
  intro z za zb
  have m : z ∈ D := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    exact (mem_filter.mp za).1
  exact ne (congrArg Subtype.val
    (((part.fiber ⟨z,m⟩ ⟨a,ha⟩).mp za).symm.trans ((part.fiber _ ⟨b,hb⟩).mp zb)))

theorem union_blocks : (blocks D R).biUnion (fun t => t) = D := by
  ext z
  rw [mem_biUnion]
  constructor
  · rintro ⟨a,m,e⟩
    obtain ⟨x,_,rfl⟩ := mem_image.mp m
    exact (mem_filter.mp e).1
  intro m
  exact ⟨_,mem_image_of_mem _ m,part.belongs.mpr (part.refl z m)⟩

theorem mass : ∑ B ∈ blocks D R, B.card = D.card := by
  have e := card_biUnion part.blocks_disjoint
  rw [part.union_blocks] at e
  exact e.symm

end Partition

theorem Proper.many (p : Proper S D R) : 1 < (blocks D R).card := by
  by_contra! h
  apply p.separate
  apply Finset.Subset.antisymm p.sub
  rintro ⟨x,y⟩ m
  obtain ⟨hx,hy⟩ := mem_product.mp m
  exact (p.same ⟨x,hx⟩ ⟨y,hy⟩).mp (Subtype.ext (card_le_one.mp h
    _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hy)))

theorem block_subset (B : Label D R) : B.val ⊆ D := by
  obtain ⟨x,rfl⟩ := represented B
  exact filter_subset _ _

theorem Proper.smaller (p : Proper S D R) (B : Label D R) : B.val.card < D.card := by
  apply card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨block_subset B,fun e => p.separate ?_⟩
  have same (x : ↥D) := (p.fiber x B).mp (e.symm ▸ x.property)
  apply Finset.Subset.antisymm p.sub
  rintro ⟨x,y⟩ m
  obtain ⟨hx,hy⟩ := mem_product.mp m
  exact (p.same ⟨x,hx⟩ ⟨y,hy⟩).mp ((same _).trans (same _).symm)

end QIso.Soluble
