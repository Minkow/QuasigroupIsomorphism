import Quasigroup.ClosedExtension
import Mathlib.GroupTheory.Sylow

/-! A central quotient that is a p-group forces the commutator
subgroup with the ambient group into a characteristic Sylow subgroup. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Separation
open Subgroup
universe u v w
variable {G : Type u} [Group G] {H K L T : Subgroup G}

namespace Extension
variable {W : Type u} [Group W] {D : Type u} [Group D]
    {π : G →* W} {η : W →* D} {x y : G}
variable {p : ℕ} [Fact p.Prime]

variable [Finite G] (f : G →* W) (pg : IsPGroup p (H.map f)) (P : Sylow p H)
include pg

theorem represents (x : H) : ∃ y ∈ (P : Subgroup H), f y.val = f x.val := by
  have h : Function.Surjective (f.subgroupMap H) := by
    rintro ⟨_,a,m,rfl⟩
    exact ⟨⟨a,m⟩,rfl⟩
  have e := (P.mapSurjective h).is_maximal' (pg.to_subgroup ⊤) le_top
  rw [Sylow.coe_mapSurjective] at e
  obtain ⟨y,m,t⟩ := (show f.subgroupMap H x ∈
    (P : Subgroup H).map (f.subgroupMap H) by rw [←e]; trivial)
  exact ⟨y,m,congrArg (fun v : H.map f => v.val) t⟩

variable (c : Central f.ker)
include c

theorem invariant : (P : Subgroup H).Characteristic := by
  apply P.characteristic_of_normal
  constructor
  intro x m g
  obtain ⟨y,n,e⟩ := represents f pg P g
  have eq : g*x*g⁻¹ = y*x*y⁻¹ := by
    apply Subtype.ext
    apply mul_right_cancel (b := x.val⁻¹)
    exact same_left c e.symm x.val
  rw [eq]
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _ n m) (Subgroup.inv_mem _ n)

theorem contained [H.Normal] :
    ⁅(⊤ : Subgroup G),H⁆ ≤ (P : Subgroup H).map H.subtype := by
  apply commutator_le.mpr
  intro x _ a m
  obtain ⟨y,n,e⟩ := represents f pg P ⟨a,m⟩
  change f y.val = f a at e
  have v := Subgroup.characteristic_iff_le_comap.mp (invariant f pg P c) (MulAut.conjNormal x) n
  have l := (P : Subgroup H).mul_mem v ((P : Subgroup H).inv_mem n)
  exact ⟨_,l,same_right c e x⟩

theorem of_central [H.Normal] (span : H ≤ ⁅(⊤ : Subgroup G),H⁆) : IsPGroup p H := by
  let S := Classical.arbitrary (Sylow p H)
  have e := span.trans (contained f pg S c)
  have k : H = (S : Subgroup H).map H.subtype :=
    le_antisymm e (Subgroup.map_subtype_le _)
  rw [k]
  exact S.isPGroup'.map _

end Extension
end QIso.Separation
