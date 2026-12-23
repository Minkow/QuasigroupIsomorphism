import Quasigroup.CutBlock

/-! Passing from the stabilizer of a single block to the common block kernel creates a boundary no larger than the original permutation cost. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Cut
open Subgroup Factors Separation Moving
universe u v w z
variable {G : Type u} [Group G] {W : Type v} [Group W] {f : G →* W}
  {H U V : Subgroup G} {m n : ℕ}

variable [Finite G]

theorem kernel_step [H.Normal] (le : H ≤ U) (h : H.index ≤ m) :
    Peel m (⊤ : Subgroup U) (H.subgroupOf U) := by
  apply Peel.normal_step ((inferInstance : H.Normal).subgroupOf U)
  exact (Nat.le_of_dvd (Nat.pos_of_ne_zero index_ne_zero_of_finite)
    (relIndex_dvd_index_of_le le)).trans h

theorem boundary [H.Normal] (le : H ≤ U) (h : H.index ≤ m) (g : U →* W)
    (onto : Function.Surjective g) :
    Peel m ⊤ (g.comp (inclusion le)).range := by
  have r := (kernel_step le h).image g
  rw [map_top_of_surjective _ onto] at r
  have a : (H.subgroupOf U).map g = (g.comp (inclusion le)).range := by
    ext x
    constructor
    · rintro ⟨y,k,rfl⟩
      exact ⟨⟨y.val,k⟩,rfl⟩
    rintro ⟨y,rfl⟩
    exact ⟨inclusion le y,y.property,rfl⟩
  rwa [←a]

theorem project_kernel [H.Normal] (h : H.index ≤ m) :
    residual m (⊤ : Subgroup G) = (residual m (⊤ : Subgroup H)).map H.subtype := by
  rw [map_subtype,(Peel.normal_step inferInstance h).same]

theorem kernel_cost [H.Normal] (h : H.index ≤ m) :
    (residual m (⊤ : Subgroup G)).index = (residual m (⊤ : Subgroup H)).index * H.index := by
  let T := residual m (⊤ : Subgroup G)
  have t : T ≤ H := (Peel.normal_step inferInstance h).contains
  have k : T.subgroupOf H = residual m (⊤ : Subgroup H) := by
    apply Subgroup.map_injective H.subtype_injective
    rw [map_subgroupOf_eq_of_le t]
    exact project_kernel h
  rw [←relIndex_mul_index t,relIndex,k]

end QIso.Cut

