import Supplement.Recognition.Flag
import Supplement.Recognition.OrbitBound
import Supplement.FixedLines

/-!
# Determinant-one steps on projective points

Given two points outside a subspace, one shear sends the first
to the second projectively while fixing that subspace pointwise.
This holds also over the binary field and in codimension one.
-/

noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Recognition
open Module Submodule Polar Isometry
universe u v w
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]

theorem outside {U : Submodule K V} (d : finrank K U < finrank K V) [Finite V] :
    ∃ x, x ∉ U := by
  have t : finrank K U < finrank K (⊤ : Submodule K V) := by rwa [finrank_top]
  obtain ⟨x,_,m⟩ := larger le_top t
  exact ⟨x,m⟩

theorem functional {U : Submodule K V} {x : V} (h : x ∉ U) :
    ∃ f : Dual K V, (∀ y ∈ U, f y = 0) ∧ f x = 1 := by
  obtain ⟨f,l,k⟩ := LinearMap.exists_extend_of_notMem (0 : U →ₗ[K] K) h 1
  exact ⟨f,fun _ m => DFunLike.congr_fun l ⟨_,m⟩,k⟩

variable (p : ℕ) [Fact p.Prime] [CharP K p]
include p

theorem det_of_drop {g : V ≃ₗ[K] V} {U : Submodule K V}
    (a : ∀ v, g v - v ∈ U) (b : ∀ v ∈ U, g v = v) : g ∈ LinearEquiv.det.ker := by
  let h : (⊤ : Subgroup (V ≃ₗ[K] V)) := ⟨g,trivial⟩
  have d : Drops h ⊤ U := fun x _ => a x
  have e : Drops h U ⊥ := fun x m => (Submodule.mem_bot K).mpr (sub_eq_zero.mpr (b x m))
  have t : g^p = 1 := by
    apply LinearEquiv.ext
    intro x
    have z := d.power p e x trivial
    rw [mem_bot,sub_eq_zero] at z
    exact z
  rw [MonoidHom.mem_ker]
  apply Units.ext
  apply frobenius_inj K p
  rw [frobenius_def,frobenius_def,←Units.val_pow_eq_pow_val,←map_pow,t,map_one,
    Units.val_one,one_pow]

theorem det_shear (x : V) (f : Dual K V) (z : f x = 0) : shear x f z ∈ LinearEquiv.det.ker := by
  apply det_of_drop p (U := K ∙ x)
  · intro v
    change v + f v • x - v ∈ (K ∙ x : Submodule K V)
    rw [add_sub_cancel_left]
    exact mem_span_singleton.mpr ⟨_,rfl⟩
  intro v m
  obtain ⟨c,rfl⟩ := mem_span_singleton.mp m
  change c • x + f (c • x) • x = _
  rw [map_smul,z,smul_zero,zero_smul,add_zero]

omit p [Fact p.Prime] [CharP K p] in
theorem common_functional {U : Submodule K V} {x y : V} (n : x ∉ U) (m : y ∉ U) :
    ∃ f : Dual K V, (∀ v ∈ U, f v = 0) ∧ f x ≠ 0 ∧ f y ≠ 0 := by
  obtain ⟨a,t,e⟩ := functional n
  obtain ⟨b,u,k⟩ := functional m
  by_cases r : a y = 0
  · by_cases s : b x = 0
    · exact ⟨a+b,fun v h => by simp [t v h,u v h],by simp [e,s],by simp [r,k]⟩
    exact ⟨b,u,s,k ▸ one_ne_zero⟩
  exact ⟨a,t,e ▸ one_ne_zero,r⟩

theorem projective_step {U : Submodule K V} {x y : V} (n : x ∉ U) (m : y ∉ U) :
    ∃ (g : V ≃ₗ[K] V), g ∈ LinearEquiv.det.ker ∧ (∀ v ∈ U, g v = v) ∧
      ∃ c : K, c ≠ 0 ∧ g x = c • y := by
  obtain ⟨f,t,a,b⟩ := common_functional n m
  let w := (f y)⁻¹ • y - (f x)⁻¹ • x
  have h : f w = 0 := by
    rw [show w = _ - _ from rfl,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
      inv_mul_cancel₀ b,inv_mul_cancel₀ a,sub_self]
  refine ⟨_,det_shear p w f h,?_,f x * (f y)⁻¹,mul_ne_zero a (inv_ne_zero b),?_⟩
  · intro v e
    change v + f v • w = v
    rw [t _ e,zero_smul,add_zero]
  change x + f x • w = _
  unfold w
  rw [smul_sub,smul_smul,smul_smul,mul_inv_cancel₀ a,one_smul,add_sub_cancel]

end QIso.Supplement.Recognition
