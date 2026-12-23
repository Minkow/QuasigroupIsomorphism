import Quasigroup.JointRename
import Quasigroup.OrbitData

/-! Renaming a marked set induces bijections on marked letters,
parameter lists, trace fibres and stable closure rows. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry
open Finset
universe u v
variable {X : Type u} {Y : Type v} [DecidableEq X] [DecidableEq Y]
    {A : Finset X} {B : Finset Y} {s : ℕ}

structure Marked (A : Finset X) (B : Finset Y) where
  e : X ≃ Y
  image : A.image e = B

namespace Marked
variable (w : Marked A B)

def symm : Marked B A :=
  ⟨w.e.symm,(congrArg (Finset.image w.e.symm) w.image).symm.trans (by simp [image_image])⟩

omit [DecidableEq X] in
include w in
theorem card : A.card = B.card := (card_image_of_injective A w.e.injective).symm.trans
  (congrArg Finset.card w.image)

omit [DecidableEq X] in
theorem mem (x : X) : x ∈ A ↔ w.e x ∈ B := by
  exact (show x ∈ A ↔ w.e x ∈ A.image w.e by simp).trans
    (iff_of_eq (congrArg (w.e x ∈ ·) w.image))

def sub : ↥A ≃ ↥B := w.e.subtypeEquiv w.mem

omit [DecidableEq X] in
theorem sub_apply (x : ↥A) : (w.sub x).val = w.e x.val := rfl

theorem sub_image (S : Finset (↥A)) :
    (S.image w.sub).image Subtype.val = (S.image Subtype.val).image w.e := by
  rw [image_image,image_image]; rfl

theorem restrict_list (l : List (↥A)) :
    (l.map w.sub).toFinset = l.toFinset.image w.sub := by ext; simp

def Related (F : Rows X) (G : Rows Y) := ∀ S, (F S).image w.e = G (S.image w.e)

namespace Related
variable {w : Marked A B} {F : Rows X} {G : Rows Y} (h : w.Related F G)
include h

theorem back : w.symm.Related G F := by
  intro S
  change (G S).image w.e.symm = F (S.image w.e.symm)
  have e := h (S.image w.e.symm)
  simp [image_image] at e
  rw [← e,image_image]
  simp

omit [DecidableEq X] in
theorem at_entry (S : Finset X) (x : X) : x ∈ F S ↔ w.e x ∈ G (S.image w.e) := by
  rw [← h S]; simp

theorem fibre (S : Finset X) (x : X) :
    (traceFiber A F S x).image w.e = traceFiber B G (S.image w.e) (w.e x) := by
  ext y
  obtain ⟨z,rfl⟩ := w.e.surjective y
  simp only [traceFiber,mem_filter,mem_image,Equiv.apply_eq_iff_eq,exists_eq_right]
  rw [← w.mem,h.at_entry,image_insert]

theorem stable (D : Stable A s) (eq : D.F = F) : ∃ E : Stable B s, E.F = G := by
  subst F
  refine ⟨⟨G,?_,?_,?_,?_⟩,rfl⟩
  · intro S size
    have sz := (card_image_le (f := w.e.symm)).trans size
    have a := image_mono w.e (D.initial sz)
    rw [h] at a
    simpa [image_image] using a
  · intro S size y hy
    have sz := (card_image_le (f := w.e.symm)).trans size
    have a := image_mono w.e (D.delete sz _ (mem_image_of_mem w.e.symm hy))
    rw [h,h,image_erase w.e.injective] at a
    simpa [image_image] using a
  · intro S size y hy
    have sz := (card_image_le (f := w.e.symm)).trans_lt size
    have m := (h.back.at_entry S y).mp hy
    have a := image_mono w.e (D.adjoin sz _ m)
    rw [h,h,image_insert] at a
    simpa [symm,image_image] using a
  intro S size y
  have sz := (card_image_le (f := w.e.symm)).trans_lt size
  rcases D.fibres sz (w.e.symm y) with p|q
  · exact Or.inl ((h.back.at_entry S y).mpr p)
  have a := image_mono w.e q
  rw [h,h.fibre,image_insert] at a
  exact Or.inr (by simpa [image_image] using a)

end Related
end Marked
end QIso.Geometry
