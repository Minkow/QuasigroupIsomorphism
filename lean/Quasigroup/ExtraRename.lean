import Quasigroup.ProbePrefix

/-! Renaming commutes with collection of every small terminal fibre.
By the size lemma, all legal prefixes occur in the bounded pool. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Marked
open Finset Prefix Probe
universe u v
variable {X : Type u} {Y : Type v} [DecidableEq X] [DecidableEq Y]
    {A : Finset X} {B : Finset Y} {s k b C : ℕ}
    {w : Marked A B} {F : Rows X} {G : Rows Y}

theorem all_indices (w : Marked A B) {b C : ℕ} (d : Catalogue.Index B (Kind b C)) :
    w.index (w.symm.index d) = d := by
  have e : w.symm.sub = w.sub.symm := by ext; rfl
  simp [index,e,List.map_map]

theorem allowed (w : Marked A B) (k s : ℕ) (d : Catalogue.Index A (Kind b C)) (S : Finset X) :
    (tests A k b C s).allowed d S →
      (tests B k b C s).allowed (w.index d) (S.image w.e) := by
  rintro ⟨a,t,g⟩
  refine ⟨(List.length_map ..).trans a,by simpa only [index,List.length_map] using t,?_⟩
  simp only [index,w.restrict_list,← image_union,w.sub_image,g]

variable (h : w.Related F G)
include h

theorem field_size (k s : ℕ) (d : Catalogue.Index A (Kind b C)) :
    ((tests A k b C s).field C F d).card =
      ((tests B k b C s).field C G (w.index d)).card := by
  rw [← field_eq h k s d,card_image_of_injective _ w.sub.injective]

theorem extras_le (k : ℕ) [Fintype X] [Fintype Y] (fit : b+3 ≤ s) (C : ℕ) (S : Finset X) :
    (((tests A k b C s).extras C s F S).biUnion id).image w.e ⊆
      ((tests B k b C s).extras C s G (S.image w.e)).biUnion id := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  obtain ⟨R,hR,i⟩ := mem_biUnion.mp hx
  obtain ⟨d,hd,rfl⟩ := mem_image.mp hR
  obtain ⟨leg,price⟩ := (mem_filter.mp hd).2
  have legal := w.allowed k s d S leg
  have src := Catalogue.source (J := tests B k b C s) (fun t => (arity t).trans fit) legal
  have use : (tests B k b C s).collect C G (w.index d) (S.image w.e) := by
    refine ⟨legal,?_⟩
    rw [← w.card,← field_size h]
    simpa only [index,List.length_map] using price
  refine mem_biUnion.mpr ⟨_,mem_image_of_mem _ (mem_filter.mpr ⟨src,use⟩),?_⟩
  dsimp only [id]
  rw [← field_eq h,w.sub_image]
  exact mem_image_of_mem _ i

theorem extras_eq (k : ℕ) [Fintype X] [Fintype Y] (fit : b+3 ≤ s) (C : ℕ) (S : Finset X) :
    (((tests A k b C s).extras C s F S).biUnion id).image w.e =
      ((tests B k b C s).extras C s G (S.image w.e)).biUnion id := by
  apply Subset.antisymm (extras_le h k fit C S)
  have g := image_mono w.e (extras_le h.back k fit C (S.image w.e))
  simpa [symm,image_image] using g

end QIso.Geometry.Marked
