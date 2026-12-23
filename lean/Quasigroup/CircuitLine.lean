import Quasigroup.CircuitJoin
import Quasigroup.BridgeFan

/-! Contract all but three elements of a circuit, leaving the two
prescribed independent endpoints and one interior point. -/
set_option autoImplicit false
namespace QIso.Geometry.Rank
open Finset
universe u v
variable {X : Type u} [DecidableEq X] {Y : Type v} [DecidableEq Y] {R : Rank X}
    {x y z : X} {B C : Finset X} {h : ℕ}

theorem Apart.ne (p : R.Apart B x y) : x ≠ y := fun e =>
  p.right (R.member (mem_insert.mpr (Or.inl e.symm)))

theorem Apart.two_free (p : R.Apart ∅ x y) : R.r {x,y} = ({x,y} : Finset X).card :=
  p.adjoin_free (by simp)

theorem Circuit.third (c : R.Circuit C) (pair : R.Apart ∅ x y) :
    ∃ z ∈ C, z ≠ x ∧ z ≠ y := by
  have ns : ¬C ⊆ {x,y} := fun sub => c.dep.ne (free_subset pair.two_free sub)
  obtain ⟨z,hz,e⟩ := not_subset.mp ns
  exact ⟨z,hz,by simpa using e⟩

theorem Circuit.missing (c : R.Circuit C) (hx : x ∈ C) (hz : z ∈ C) (zx : z ≠ x)
    (sub : B ⊆ C) (a : x ∉ B) (b : z ∉ B) : ¬R.Has B z :=
  no_dependence (c.omit hx) (subset_erase.mpr ⟨sub,a⟩) (mem_erase.mpr ⟨zx,hz⟩) b

theorem Circuit.seed (c : R.Circuit C) (pair : R.Apart ∅ x y)
    (hx : x ∈ C) (hy : y ∈ C) (len : C.card ≤ h) :
    ∃ (L : List X) (z : X), L.length ≤ h ∧ R.Adds {x,y} L ∧ R.Interior L.toFinset x y z := by
  obtain ⟨z,hz,zx,zy⟩ := c.third pair
  let T := C.erase z
  let S := T \ {x,y}
  have sub : ({x,y} : Finset X) ⊆ T := insert_subset (mem_erase.mpr ⟨zx.symm,hx⟩)
    (singleton_subset_iff.mpr (mem_erase.mpr ⟨zy.symm,hy⟩))
  have eq : S ∪ {x,y} = T := sdiff_union_of_subset sub
  have le : S ⊆ C := (show S ⊆ T from sdiff_subset).trans (erase_subset _ _)
  have xs : x ∉ S := by simp [S]
  have ys : y ∉ S := by simp [S]
  have zs : z ∉ S := by simp [S,T]
  refine ⟨S.toList,z,by rw [length_toList]; exact (card_le_card le).trans len,?_,?_⟩
  · rw [Adds,toList_toFinset,eq,length_toList,pair.two_free,
      show S.card = T.card-({x,y} : Finset X).card from card_sdiff_of_subset sub,
      Nat.sub_add_cancel (card_le_card sub)]
    exact c.omit hz
  rw [toList_toFinset]
  refine ⟨?_,c.missing hy hz zy (insert_subset hx le) (by simp [pair.ne.symm,ys])
    (by simp [zx,zs]),c.missing hx hz zx (insert_subset hy le) (by simp [pair.ne,xs])
    (by simp [zy,zs])⟩
  rw [union_insert,union_singleton] at eq
  rw [eq]
  exact c.close hz

theorem Circuit.pull {D : Finset Y} (i : Y ↪ X) (c : R.Circuit (D.image i)) :
    (R.pull i).Circuit D := by
  have h := c.dep
  rw [card_image_of_injective _ i.injective] at h
  refine ⟨h,fun T sub => ?_⟩
  exact (c.minimal _ ((image_ssubset_image i.injective).mpr sub)).trans
    (card_image_of_injective _ i.injective)

end QIso.Geometry.Rank
