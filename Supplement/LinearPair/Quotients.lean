import Supplement.LinearPair.Generators
import Supplement.NaturalPerfect
import Supplement.ProjectiveLaw

/-!
# Transport through the natural linear action and its central quotient
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement
open Matrix Module Subgroup
universe u v

theorem pair_image {G : Type u} [Group G] {H : Type v} [Group H] (f : G →* H)
    (onto : Function.Surjective f) (m : ∃ x y : G, Subgroup.closure {x,y} = ⊤) :
    ∃ x y : H, Subgroup.closure {x,y} = ⊤ := by
  obtain ⟨x,y,t⟩ := m
  have a := MonoidHom.map_closure f {x,y}
  rw [t,map_top_of_surjective _ onto,Set.image_pair] at a
  exact ⟨f x,f y,a.symm⟩

def LinearImage (G : Type v) [Group G] : Prop :=
  ∃ (K : Type v) (_ : Field K) (_ : Finite K) (n : ℕ), 5 ≤ n ∧
    ∃ f : SpecialLinearGroup (Fin n) K →* G, Function.Surjective f

theorem LinearImage.pair {G : Type v} [Group G] (l : LinearImage G) :
    ∃ x y : G, Subgroup.closure {x,y} = ⊤ := by
  obtain ⟨K,_,_,n,h,f,s⟩ := l
  exact pair_image f s (LinearPair.pair (N := Fin n) (by rwa [Fintype.card_fin]))

theorem LinearImage.image {G H : Type v} [Group G] [Group H] (l : LinearImage G)
    (m : G →* H) (s : Function.Surjective m) : LinearImage H := by
  obtain ⟨K,_,_,n,h,f,o⟩ := l
  exact ⟨K,inferInstance,inferInstance,n,h,m.comp f,s.comp o⟩

variable {K V : Type v} [Field K] [Finite K] [AddCommGroup V] [Module K V] [Finite V]

theorem LinearImage.special (h : 5 ≤ finrank K V) :
    LinearImage (LinearEquiv.det.ker : Subgroup (V ≃ₗ[K] V)) := by
  obtain ⟨f,t⟩ := special_range K V
  rw [←t]
  exact ⟨K,inferInstance,inferInstance,finrank K V,h,f.rangeRestrict,f.rangeRestrict_surjective⟩

theorem LinearImage.model (h : 9 ≤ finrank K V) :
    LinearImage (Projectivization (⊤ : Subgroup (V ≃ₗ[K] V))) := by
  unfold Projectivization Derived
  rw [special_derived h]
  exact (LinearImage.special (by omega : 5 ≤ finrank K V)).image
    (QuotientGroup.mk' _) (QuotientGroup.mk'_surjective _)

end QIso.Supplement
