import Quasigroup.PerfectLifts

/-!
# Recovering a perfect image from its projectivization

Only equality of images is used. The homomorphism from the given group
to the group on the new coordinates is constructed after this step.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement
open Subgroup Separation
universe u v w
variable {A : Type u} [Group A] {B : Type v} [Group B] {H : Type w} [Group H]

def ProjectivelyEqual (M N : Subgroup H) : Prop :=
  M.map (QuotientGroup.mk' (center H)) = N.map (QuotientGroup.mk' (center H))

theorem derived_inclusion {M N : Subgroup H} (h : ProjectivelyEqual M N) :
    ⁅M,M⁆ ≤ ⁅N,N⁆ := by
  let π := QuotientGroup.mk' (center H)
  have k : Extension.Central π.ker := by
    rw [Extension.central_iff,QuotientGroup.ker_mk']
  have get (x : H) (m : x ∈ M) : ∃ y ∈ N, π y = π x := by
    apply Subgroup.mem_map.mp
    rw [←show M.map π = N.map π from h]
    exact mem_map_of_mem π m
  apply commutator_le.mpr
  intro x hx y hy
  obtain ⟨r,hr,e⟩ := get x hx
  obtain ⟨s,hs,d⟩ := get y hy
  rw [Extension.same_left k e.symm,Extension.same_right k d.symm]
  exact commutator_mem_commutator hr hs

theorem restore {M N : Subgroup H} (h : ProjectivelyEqual M N)
    (a : Perfect M) (b : Perfect N) : M = N := by
  have eq := le_antisymm (derived_inclusion h)
    (derived_inclusion (M := N) (N := M) (Eq.symm h))
  rwa [show ⁅M,M⁆ = M from a,show ⁅N,N⁆ = N from b] at eq

theorem perfect_range (φ : A →* H) (a : Perfect (⊤ : Subgroup A)) :
    Perfect φ.range := by
  rw [MonoidHom.range_eq_map]
  exact a.image φ

theorem compare_images (α : A →* H) (β : B →* H)
    (a : Perfect (⊤ : Subgroup A)) (b : Perfect (⊤ : Subgroup B))
    (matchProjective : ProjectivelyEqual α.range β.range)
    (inj : Function.Injective β) :
    ∃ q : A →* B, Function.Surjective q ∧ ∀ g, β (q g) = α g := by
  have e := restore matchProjective (perfect_range α a) (perfect_range β b)
  let f := α.codRestrict β.range (fun g => by rw [←e]; exact ⟨g,rfl⟩)
  have onto : Function.Surjective f := by
    rintro ⟨y,hy⟩
    rw [←e] at hy
    obtain ⟨x,rfl⟩ := hy
    exact ⟨x,rfl⟩
  let i := MonoidHom.ofInjective inj
  refine ⟨i.symm.toMonoidHom.comp f,i.symm.surjective.comp onto,fun g => ?_⟩
  exact congrArg Subtype.val (i.apply_symm_apply (f g))

end QIso.Supplement
