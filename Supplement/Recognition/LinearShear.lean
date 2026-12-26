import Supplement.Recognition.Displacement

/-!
# Moving ordinary projective points

Projective matching has no restriction on the fixed subspace.
An exact vector match additionally allows us to keep a functional
fixed if the intermediate vector has the prescribed value.
-/

noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Recognition
open Module Submodule Polar Isometry
universe u v w
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]

abbrev Special (K V : Type v) [Field K] [AddCommGroup V] [Module K V] :=
  (⁅(⊤ : Subgroup (V ≃ₗ[K] V)),⊤⁆ : Subgroup (V ≃ₗ[K] V))

variable [Finite K] [Finite V] (p : ℕ) [Fact p.Prime] [CharP K p] (hi : 2 < finrank K V)
include p hi

theorem of_drop {g : V ≃ₗ[K] V} {U : Submodule K V}
    (a : ∀ v, g v - v ∈ U) (b : ∀ v ∈ U, g v = v) : g ∈ Special K V := by
  rw [Special,special_derived hi]
  exact det_of_drop p a b

theorem transvection (x : V) (f : Dual K V) (z : f x = 0) :
    ∃ g : Special K V, ∀ v, g.val v = v + f v • x := by
  refine ⟨⟨shear x f z,?_⟩,fun _ => rfl⟩
  rw [Special,special_derived hi]
  exact det_shear p x f z

omit hi in
theorem linear_match (size : 2 < finrank K V ∨ 3 < Nat.card K)
    {U : Submodule K V} {x y : V} (n : x ∉ U) (m : y ∉ U) :
    ∃ g : Special K V, (∀ v ∈ U, g.val v = v) ∧ ∃ c : K, c ≠ 0 ∧ g.val x = c • y := by
  obtain ⟨g,t,l,k⟩ := projective_step p n m
  refine ⟨⟨g,?_⟩,l,k⟩
  rwa [Special,special_derived_of size]

theorem shear_step {U : Submodule K V} {x y : V} (n : x ∉ U) (m : y ∉ U ⊔ K ∙ x) :
    ∃ g : Special K V, (∀ v ∈ U, g.val v = v) ∧ g.val x = y ∧
      ∀ f : Dual K V, f x = f y → ∀ v, f (g.val v) = f v := by
  obtain ⟨a,t,e⟩ := functional n
  let W := U ⊔ K ∙ x
  obtain ⟨b,k,l⟩ := LinearMap.exists_extend_of_notMem (a.comp W.subtype) m 1
  have h (v : V) (w : v ∈ W) : b v = a v := DFunLike.congr_fun k ⟨v,w⟩
  have r : b x = 1 := (h x (Submodule.mem_sup_right (mem_span_singleton_self _))).trans e
  obtain ⟨g,j⟩ := transvection p hi (y-x) b (by rw [map_sub,l,r,sub_self])
  refine ⟨g,fun v mv => ?_,by rw [j,r,one_smul,add_sub_cancel],?_⟩
  · rw [j,h _ (Submodule.mem_sup_left mv),t _ mv,zero_smul,add_zero]
  intro f u v
  rw [j,map_add,map_smul,map_sub,u,sub_self,smul_zero,add_zero]

theorem match_at {U : Submodule K V} {x y z : V} (n : x ∉ U) (m : y ∉ U)
    (l : z ∉ U ⊔ plane K x y) :
    ∃ g : Special K V, (∀ v ∈ U, g.val v = v) ∧ g.val x = y ∧
      ∀ r : Dual K V, r x = r z → r y = r z → ∀ v, r (g.val v) = r v := by
  obtain ⟨a,f,u,r⟩ := shear_step p hi n (y := z)
    (fun e => l (sup_le_sup le_rfl (show (K ∙ x : Submodule K V) ≤ plane K x y from le_sup_left) e))
  obtain ⟨b,k,v,s⟩ := shear_step p hi m (y := z)
    (fun e => l (sup_le_sup le_rfl (show (K ∙ y : Submodule K V) ≤ plane K x y from le_sup_right) e))
  refine ⟨b⁻¹*a,fun w t => b.val.symm_apply_eq.mpr ((f w t).trans (k w t).symm),
    b.val.symm_apply_eq.mpr (u.trans v.symm),?_⟩
  intro c dx dy w
  change c (b.val.symm (a.val w)) = c w
  rw [←s c dy (b.val.symm _),b.val.apply_symm_apply,r c dx]

end QIso.Supplement.Recognition
