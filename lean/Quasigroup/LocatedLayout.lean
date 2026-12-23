import Quasigroup.LocatedPairImages
import Quasigroup.LayoutTransfer
import Quasigroup.StageExit

/-! The base of a positive layout embeds into the located table. Its gain and the two-block escape can both be read back as extensions by old orbit names. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry
open Finset
universe u v w
variable {α : Type u} {β : Type v} {γ : Type w}
  [Fintype α] [Fintype β] [Fintype γ]
  {P : Table α} {Q : Table β} {R : Table γ}
  {H : Stage P} {K : Stage Q} {M : Stage R}

namespace Stage
open ZScale
variable {z : ℕ} {A : Finset H.Orbits} {r : H.Slow z}
  (U : (data r).Output A Synthetic.veblenYoung)

def includeLayout : Inclusion (U.base (valid r)) H where
  i := ⟨Subtype.val,Subtype.val_injective⟩
  prod _ _ := rfl
  old := by
    rw [← known r]
    ext x
    constructor
    · rintro ⟨y,m,rfl⟩
      exact (U.in_base _ _).mp m
    exact fun hx => ⟨⟨x,U.has_root hx⟩,(U.in_base _ _).mpr hx,rfl⟩

def layoutNames := univ.image (includeLayout U).name

theorem layoutSpan : H.spanned (layoutNames U) = U.extension := by
  have all : (U.base (valid r)).spanned univ = univ :=
    eq_univ_of_forall fun _ => (U.base _).contains_name (mem_univ _)
  have t := (includeLayout U).spread univ
  rw [all,coe_univ,Set.image_univ] at t
  apply coe_injective
  refine t.symm.trans ?_
  exact Set.ext fun x => ⟨by rintro ⟨y,rfl⟩; exact y.property,fun h => ⟨⟨x,h⟩,rfl⟩⟩

theorem layoutGain : H.gain (layoutNames U) = U.growth := by
  rw [gain,layoutSpan]
  rfl

def blockNames (x : ↥U.extension) :=
  ((U.base (valid r)).touched (Glue.block (U.family (valid r)).E x)).image
    (includeLayout U).name

abbrev LargePair (x y : ↥U.extension) :=
  Glue.Escape U.table ↑(U.base (valid r)).S (U.family (valid r)).E (H.S.card*2^(z^6)) x y

abbrev BoundedBlocks :=
  ∀ x, Glue.Small U.table ↑(U.base (valid r)).S (U.family (valid r)).E (H.S.card*2^(z^6)) x

theorem largePair_names {x y : ↥U.extension} (e : LargePair U x y) :
    H.Pair (z^6) (blockNames U x) (blockNames U y) := by
  have h : Glue.Escape U.table ↑(U.base (valid r)).S (U.family (valid r)).E
      ((U.base (valid r)).S.card*2^(z^6)) x y := by
    rw [U.base_size]
    exact e
  exact ((U.base (valid r)).extract h).includeNames (includeLayout U)

theorem blockNames_in (x : ↥U.extension) : blockNames U x ⊆ layoutNames U :=
  image_subset_image (subset_univ _)

end Stage

end QIso.Geometry

