import Quasigroup.CutBlock

/-! Intersect the row conditions in the original domain, then map the intrinsic residual to all chosen blocks. The index bound holds even for rows whose images are proper. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Cut
open Subgroup Factors Separation Moving
universe u v w z
variable {G : Type u} [Group G] {W : Type v} [Group W] {f : G →* W}
  {H U V : Subgroup G} {m n : ℕ}

variable {I : Type w} (B : I → Block.{u,v} G m)

def joint := ⨅ i, (B i).R.comap (B i).view

theorem within_row (i : I) : joint B ≤ (B i).R.comap (B i).view := iInf_le _ i

def row (i : I) : joint B →* (B i).R :=
  ((B i).view.comp (joint B).subtype).codRestrict (B i).R
    (fun x => within_row B i x.property)

def Separates := ∀ x y, (∀ i, (B i).view x = (B i).view y) → x = y

theorem row_sep (t : Separates B) (x y : joint B) (h : ∀ i, row B i x = row B i y) :
    x = y := Subtype.ext (t x y (fun i => congrArg Subtype.val (h i)))

theorem index [Fintype I] : (joint B).index ≤ ∏ i, (B i).R.index :=
  (index_iInf_le _).trans
    (Finset.prod_le_prod' fun i _ => (B i).cost)

variable [Finite G]

theorem contained : residual m (⊤ : Subgroup G) ≤ joint B := by
  refine le_iInf ?_
  intro i
  exact map_le_iff_le_comap.mp (B i).image.le

def inside := (residual m (⊤ : Subgroup G)).subgroupOf (joint B)

instance normal_inside : (inside B).Normal := (normal_top m).subgroupOf _

theorem inside_ambient : (inside B).map (joint B).subtype = residual m (⊤ : Subgroup G) :=
  map_subgroupOf_eq_of_le (contained B)

theorem inside_row (i : I) : (inside B).map (row B i) = ⊤ := by
  apply Subgroup.map_injective (B i).R.subtype_injective
  rw [map_map,←MonoidHom.range_eq_map,range_subtype]
  change ((inside B).map ((B i).view.comp (joint B).subtype)) = (B i).R
  rw [←map_map,inside_ambient,Block.image]

theorem inside_perfect : Perfect (inside B) := by
  apply Subgroup.map_injective (joint B).subtype_injective
  rw [map_commutator,inside_ambient]
  exact perfect _ _

end QIso.Cut

