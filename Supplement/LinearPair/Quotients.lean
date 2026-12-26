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
open _root_.Matrix Module Subgroup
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

def SLImage (T : Type v) [Group T] : Prop :=
  ∃ (K : Type v) (_ : Field K) (_ : Finite K) (n : ℕ),
    ∃ f : SpecialLinearGroup (Fin n) K →* T, Function.Surjective f

theorem LinearImage.unrestricted {T : Type v} [Group T] (a : LinearImage T) : SLImage T := by
  obtain ⟨K,_,_,n,_,m,s⟩ := a
  exact ⟨K,inferInstance,inferInstance,n,m,s⟩

theorem SLImage.pair {T : Type v} [Group T] (h : SLImage T) :
    ∃ x y : T, Subgroup.closure {x,y} = ⊤ := by
  obtain ⟨K,_,_,n,f,onto⟩ := h
  exact pair_image f onto SL.pair

theorem LinearImage.pair {G : Type v} [Group G] (l : LinearImage G) :
    ∃ x y : G, Subgroup.closure {x,y} = ⊤ :=
  l.unrestricted.pair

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

theorem LinearImage.model (h : 5 ≤ finrank K V) :
    LinearImage (Projectivization (⊤ : Subgroup (V ≃ₗ[K] V))) := by
  unfold Projectivization Derived
  rw [special_derived (by omega)]
  exact (LinearImage.special h).image
    (QuotientGroup.mk' _) (QuotientGroup.mk'_surjective _)

end QIso.Supplement
