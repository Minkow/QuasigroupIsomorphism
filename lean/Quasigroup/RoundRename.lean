import Quasigroup.ExtraRename

/-! Every simultaneous update commutes with a marking-preserving
bijection of the three-place relation. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Marked
open Finset Prefix Probe Updates
universe u v
variable {X : Type u} {Y : Type v} [DecidableEq X] [DecidableEq Y]
    {A : Finset X} {B : Finset Y} {s k b C : ℕ}
    {w : Marked A B} {F : Rows X} {G : Rows Y}

namespace Related
variable (h : w.Related F G)
include h

theorem squeeze_eq (s : ℕ) (S : Finset X) :
    (squeeze s F S).image w.e = squeeze s G (S.image w.e) := by
  simp only [squeeze,card_image_of_injective _ w.e.injective]
  split
  · unfold Related at h
    simp only [biUnion_image,← h,← image_insert,image_biUnion]
  exact image_empty _

theorem fibre_size (S : Finset X) (x : X) :
    (traceFiber A F S x).card = (traceFiber B G (S.image w.e) (w.e x)).card :=
  (card_image_of_injective _ w.e.injective).symm.trans (congrArg Finset.card (h.fibre S x))

theorem small_eq (s C : ℕ) (S : Finset X) (x : X) :
    (small A C s F S x).image w.e = small B C s G (S.image w.e) (w.e x) := by
  simp only [small,card_image_of_injective _ w.e.injective,w.card,h.fibre_size]
  split
  · exact h.fibre _ _
  exact image_empty _

theorem backward_eq (s C : ℕ) (S : Finset X) :
    (backward A C s F S).image w.e = backward B C s G (S.image w.e) := by
  simp only [backward,biUnion_image,image_union,h.small_eq,image_biUnion,image_erase w.e.injective]

variable [Fintype X] [Fintype Y]

theorem large_eq (s C : ℕ) (S : Finset X) :
    (large A C s F S).image w.e = large B C s G (S.image w.e) := by
  simp only [large,card_image_of_injective _ w.e.injective]
  split
  · apply filtered
    intro x
    rw [w.card,h.fibre_size]
  exact image_empty _

end Related

variable [Fintype X] [Fintype Y] {z : X} {z' : Y} {t : X → X → Finset X}
    {t' : Y → Y → Finset Y}

structure Aligned (w : Marked A B) (z : X) (z' : Y) (t : X → X → Finset X)
    (t' : Y → Y → Finset Y) : Prop where
  root : w.e z = z'
  thirds : ∀ x y, (t x y).image w.e = t' (w.e x) (w.e y)

namespace Aligned
variable (a : w.Aligned z z' t t') (fit : b+3 ≤ s)
include a

omit [Fintype X] [Fintype Y] in
theorem symm : w.symm.Aligned z' z t' t := by
  constructor
  · exact w.e.symm_apply_eq.mpr a.root.symm
  intro x y
  obtain ⟨i,rfl⟩ := w.e.surjective x
  obtain ⟨j,rfl⟩ := w.e.surjective y
  rw [← a.thirds]
  simp [Marked.symm,image_image]

include fit

theorem step (k C : ℕ) (h : w.Related F G) :
    w.Related (((tests A k b C s).machine C s z t).next A C s F)
      (((tests B k b C s).machine C s z' t').next B C s G) := by
  intro S
  simp only [Updates.next,card_image_of_injective _ w.e.injective,Catalogue.machine]
  split
  · rw [image_union,image_union,image_union,image_union,image_union,image_union,
      Related.backward_eq h,Related.large_eq h,Related.squeeze_eq h,extras_eq h _ fit]
    unfold Related at h
    simp only [forward,biUnion_image,← h,image_biUnion,a.thirds,
      ← image_erase w.e.injective]
  exact h S

theorem run (k C i : ℕ) :
    w.Related (((tests A k b C s).machine C s z t).run A C s i)
      (((tests B k b C s).machine C s z' t').run B C s i) := by
  induction i with
  | zero =>
    intro S
    change (insert z S).image w.e = insert z' _
    rw [image_insert,a.root]
  | succ i ih =>
    rw [Updates.step,Updates.step]
    exact a.step fit k C ih

theorem finalRows_eq (k C : ℕ) :
    w.Related (finalRows A k b C s z t (neutral A b C))
      (finalRows B k b C s z' t' (neutral B b C)) := by
  rw [finalRows,finalRows,Fintype.card_congr w.e]
  exact a.run fit _ _ _

end Aligned
end QIso.Geometry.Marked
