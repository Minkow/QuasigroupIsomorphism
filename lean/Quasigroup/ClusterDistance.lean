import Quasigroup.ClusterArray

/-! Multiplicative distance estimates for additive maps. The logarithms are the usual rank estimates for maps into a prime-field space. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Cluster
open Finset
universe u v w t s i j
variable {X : Type u} [AddCommGroup X] {Y : Type v} [AddCommGroup Y]
  [Fintype X]

theorem pos (f : X →+ Y) : 0 < volume f := by
  rw [← count]
  exact card_pos.mpr (univ_nonempty.image _)

theorem zero : volume (0 : X →+ Y) = 1 := by
  rw [← count]
  have e : univ.image (⇑(0 : X →+ Y)) = {0} := by
    ext y
    simp [eq_comm]
  rw [e,card_singleton]

theorem reverse (f : X →+ Y) : volume (-f) = volume f := by
  rw [← count,← count]
  have h : (univ.image f).image Neg.neg = univ.image (⇑(-f)) := by
    rw [image_image]
    rfl
  rw [← h,card_image_of_injective _ neg_injective]

theorem symm (f g : X →+ Y) : volume (f-g) = volume (g-f) := by
  rw [← reverse,neg_sub]

theorem add (f g : X →+ Y) : volume (f+g) ≤ volume f * volume g := by
  rw [← count,← count,← count,← card_product]
  let u := fun z : Y × Y => z.1 + z.2
  refine (card_le_card ?_).trans (card_image_le (f := u))
  intro y hy
  obtain ⟨x,h,rfl⟩ := mem_image.mp hy
  exact mem_image.mpr ⟨(f x,g x),mem_product.mpr
    ⟨mem_image_of_mem _ h,mem_image_of_mem _ h⟩,rfl⟩

theorem sub (f g : X →+ Y) : volume (f-g) ≤ volume f * volume g := by
  rw [sub_eq_add_neg]
  exact (add f (-g)).trans_eq (by rw [reverse])

theorem triangle (f g h : X →+ Y) :
    volume (f-h) ≤ volume (f-g) * volume (g-h) :=
  by simpa only [sub_add_sub_cancel] using add (f-g) (g-h)

theorem multiple {K : Type s} [Field K] [Module K Y] (c : K) (f : X →+ Y) :
    volume (c • f) ≤ volume f := by
  rw [← count,← count]
  have e : (univ.image f).image (fun x => c • x) = univ.image (⇑(c • f)) := by
    rw [image_image]
    rfl
  rw [← e]
  exact card_image_le

theorem scalar {K : Type s} [Field K] [Module K Y] {c : K} (h : c ≠ 0) (f : X →+ Y) :
    volume (c • f) = volume f :=
  le_antisymm (multiple _ _) (by simpa only [inv_smul_smul₀ h] using multiple c⁻¹ (c • f))

end QIso.Cluster

