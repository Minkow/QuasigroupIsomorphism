import Supplement.Recognition.Flag
import Supplement.Recognition.OrbitBound
import Supplement.FixedLines

/-!
# Shears and linear frames

A square-zero displacement gives a matrix of order dividing the
characteristic. Its determinant is one by injectivity of Frobenius.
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

theorem outside {U : Submodule K V} (d : finrank K U < finrank K V) [Finite V] :
    ∃ x, x ∉ U := by
  have t : finrank K U < finrank K (⊤ : Submodule K V) := by rwa [finrank_top]
  obtain ⟨x,_,m⟩ := larger le_top t
  exact ⟨x,m⟩

theorem functional {U : Submodule K V} {x : V} (h : x ∉ U) :
    ∃ f : Dual K V, (∀ y ∈ U, f y = 0) ∧ f x = 1 := by
  obtain ⟨f,l,k⟩ := LinearMap.exists_extend_of_notMem (0 : U →ₗ[K] K) h 1
  exact ⟨f,fun _ m => DFunLike.congr_fun l ⟨_,m⟩,k⟩

variable [Finite K] [Finite V] (p : ℕ) [Fact p.Prime] [CharP K p] (hi : 4 < finrank K V)
include p hi

theorem of_drop {g : V ≃ₗ[K] V} {U : Submodule K V}
    (a : ∀ v, g v - v ∈ U) (b : ∀ v ∈ U, g v = v) : g ∈ Special K V := by
  let h : (⊤ : Subgroup (V ≃ₗ[K] V)) := ⟨g,trivial⟩
  have d : Drops h ⊤ U := fun x _ => a x
  have e : Drops h U ⊥ := fun x m => (Submodule.mem_bot K).mpr (sub_eq_zero.mpr (b x m))
  have t : g^p = 1 := by
    apply LinearEquiv.ext
    intro x
    have z := d.power p e x trivial
    rw [mem_bot,sub_eq_zero] at z
    exact z
  rw [Special,special_derived (by omega),MonoidHom.mem_ker]
  apply Units.ext
  apply frobenius_inj K p
  rw [frobenius_def,frobenius_def,←Units.val_pow_eq_pow_val,←map_pow,t,map_one,
    Units.val_one,one_pow]

theorem transvection (x : V) (f : Dual K V) (z : f x = 0) :
    ∃ g : Special K V, ∀ v, g.val v = v + f v • x := by
  refine ⟨⟨shear x f z,of_drop p hi (U := K ∙ x) ?_ ?_⟩,fun _ => rfl⟩
  · intro v
    change v + f v • x - v ∈ (K ∙ x : Submodule K V)
    rw [add_sub_cancel_left]
    exact mem_span_singleton.mpr ⟨_,rfl⟩
  intro v m
  obtain ⟨c,rfl⟩ := mem_span_singleton.mp m
  change c • x + f (c • x) • x = _
  rw [map_smul,z,smul_zero,zero_smul,add_zero]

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

theorem linear_match {U : Submodule K V} (d : finrank K U ≤ 2)
    {x y : V} (n : x ∉ U) (m : y ∉ U) :
    ∃ g : Special K V, (∀ v ∈ U, g.val v = v) ∧ g.val x = y := by
  obtain ⟨z,l⟩ := outside (U := U ⊔ plane K x y) (by
    letI : FiniteDimensional K V := Module.Finite.of_finite
    have b := (finrank_add_le_finrank_add_finrank U (plane K x y)).trans
      (Nat.add_le_add d (plane_size K x y))
    omega)
  obtain ⟨g,h,k,_⟩ := match_at p hi n m l
  exact ⟨g,h,k⟩

end QIso.Supplement.Recognition
