import Supplement.BinaryForm.Orthogonal
import Supplement.LowPolar.Partners
import Supplement.LinearQuotient.Presentation

/-!
# Endpoints of the classical reduction

A nonabelian projectivization requires two dimensions. In the
linear case perfection identifies the derived group except for
the small fields in dimension two, where counting matrices suffices.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.LowPolar
open Module Submodule Polar Isometry
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  [Finite K] [Finite V]
open Subgroup Overlap
variable {O : Model K V} {n : ℕ}
  {T : Type v} [Group T]

variable {J : Subgroup (V ≃ₗ[K] V)}

omit [Finite K] in
theorem minimum (e : T ≃* Projectivization J) (na : Diagonal.Nonabelian T) :
    2 ≤ finrank K V := by
  letI : FiniteDimensional K V := Module.Finite.of_finite
  by_contra! l
  refine BinaryForm.no_nonabelian e ?_ na
  intro g _ h _
  ext x
  by_cases m : x = 0
  · rw [m,map_zero,map_zero]
  have t : (K ∙ x) = ⊤ := Submodule.eq_top_of_finrank_eq
    (le_antisymm (Submodule.finrank_le _) (by rw [finrank_span_singleton m]; omega))
  obtain ⟨a,u⟩ := mem_span_singleton.mp (show g x ∈ (K ∙ x) by rw [t]; trivial)
  obtain ⟨b,w⟩ := mem_span_singleton.mp (show h x ∈ (K ∙ x) by rw [t]; trivial)
  rw [LinearEquiv.mul_apply,LinearEquiv.mul_apply,←u,←w,map_smul,map_smul,←u,←w,smul_comm]

theorem linear_image (e : T ≃* Projectivization (⊤ : Subgroup (V ≃ₗ[K] V)))
    (d : 2 < finrank K V ∨ 3 < Nat.card K) : SLImage T := by
  have t : SLImage (Projectivization (⊤ : Subgroup (V ≃ₗ[K] V))) := by
    obtain ⟨f,u⟩ := special_range K V
    unfold Projectivization Derived
    rw [special_derived_of d,←u]
    exact ⟨K,inferInstance,inferInstance,_,(QuotientGroup.mk' _).comp f.rangeRestrict,
      (QuotientGroup.mk'_surjective _).comp f.rangeRestrict_surjective⟩
  obtain ⟨F,_,_,n,g,k⟩ := t
  exact ⟨F,inferInstance,inferInstance,n,e.symm.toMonoidHom.comp g,e.symm.surjective.comp k⟩

theorem tiny [IsSimpleGroup T] (e : T ≃* Projectivization J)
    (n : finrank K V ≤ 2) (q : Nat.card K ≤ 3) : Threshold.Square T := by
  letI : FiniteDimensional K V := Module.Finite.of_finite
  letI : Finite (V →ₗ[K] V) := Module.finite_of_finite K
  letI := Implementer.finiteLinear K V
  have b : Nat.card T ≤ Nat.card (V →ₗ[K] V) := by
    rw [Nat.card_congr e.toEquiv]
    exact (Nat.card_le_card_of_surjective _ (QuotientGroup.mk'_surjective (center (Derived J)))).trans
      (Nat.card_le_card_of_injective (fun a : Derived J => a.val.toLinearMap)
        (fun _ _ h => Subtype.ext (LinearEquiv.ext fun x => DFunLike.congr_fun h x)))
  rw [Module.natCard_eq_pow_finrank (K := K) (V := V →ₗ[K] V),finrank_linearMap K K] at b
  have k := (Nat.pow_le_pow_left q _).trans (Nat.pow_le_pow_right (by decide : 0 < 3)
    (Nat.mul_le_mul n n))
  have t : 2^40 ≤ Threshold.height (1 : T) := le_max_left _ _
  exact ⟨1,(b.trans k).trans ((by decide : 3^(2*2) ≤ (2^40)^20).trans
    (Nat.pow_le_pow_left t 20))⟩

theorem low [Finite T] [IsSimpleGroup T] (e : T ≃* Projectivization J)
    (a : Classical K V J) (h : finrank K V ≤ 6) (na : Diagonal.Nonabelian T) :
    SLImage T ∨ Threshold.Square T := by
  letI : FiniteDimensional K V := Module.Finite.of_finite
  have l := minimum e na
  letI : Nontrivial V := finrank_pos_iff.mp (by omega : 0 < finrank K V)
  rcases a.presentation with r|⟨D,r⟩
  · subst J
    by_cases t : 2 < finrank K V ∨ 3 < Nat.card K
    · exact Or.inl (linear_image e t)
    push_neg at t
    exact Or.inr (tiny e t.1 t.2)
  subst J
  right
  by_cases d : 5 ≤ finrank K V
  · exact five_six d h e
  by_cases u : 3 ≤ finrank K V
  · exact three_four u (by omega) e
  have m : finrank K V = 2 := by omega
  by_cases t : SplitCase D
  · exact split_two m t e
  unfold SplitCase Hyperbolic.Twisted at t
  push_neg at t
  exact (BinaryForm.orthogonal m t.1 t.2 e na).elim

end QIso.Supplement.LowPolar
