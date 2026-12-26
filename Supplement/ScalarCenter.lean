import Supplement.FixedLines

/-!
# Centers and projective equivalence in the natural representation
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement
open Module Submodule Subgroup
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  {J T : Subgroup (V ≃ₗ[K] V)}

theorem Classical.separates [Finite V] [Finite K] (h : Classical K V J)
    (high : 17 ≤ finrank K V) : Separates (⁅J,J⁆ : Subgroup _) := by
  letI : FiniteDimensional K V := Module.Finite.of_finite
  letI : Nontrivial V := finrank_pos_iff.mp (show 0 < finrank K V by omega)
  rcases h.presentation with e|⟨O,e⟩
  · rw [e]
    exact linear_separated (by omega)
  rw [e]
  exact Isometry.separated O high

theorem Separates.center_iff_scalar (h : Separates T) (z : T) :
    z ∈ center T ↔ ∃ c : K, ∀ x, z.val x = c • x := by
  constructor
  · intro hz
    apply scalar_of_lines K z.val.toLinearMap.toAddMonoidHom (fun a x => map_smul z.val a x)
    intro x
    change ∃ a : K, z.val x = a • x
    by_cases nx : x = 0
    · exact ⟨0,by rw [nx,map_zero,smul_zero]⟩
    have m : z.val x ∈ (K ∙ x : Submodule K V) := by
      by_contra ne
      obtain ⟨g,hg,gx,moved⟩ := h x nx (z.val x) ne
      have e := DFunLike.congr_fun
        (congrArg Subtype.val (mem_center_iff.mp hz ⟨g,hg⟩)) x
      change g (z.val x) = z.val (g x) at e
      exact moved (e.trans (congrArg z.val gx))
    obtain ⟨a,ha⟩ := mem_span_singleton.mp m
    exact ⟨a,ha.symm⟩
  rintro ⟨c,hc⟩
  apply mem_center_iff.mpr
  intro g
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  change g.val (z.val x) = z.val (g.val x)
  rw [hc,hc,map_smul]

theorem Separates.quotient_iff (h : Separates T) (a b : T) :
    (QuotientGroup.mk a : T ⧸ center T) = QuotientGroup.mk b ↔
      ∃ c : K, ∀ x, a.val x = c • b.val x := by
  rw [QuotientGroup.eq_iff_div_mem,div_eq_mul_inv,h.center_iff_scalar]
  constructor
  · rintro ⟨c,e⟩
    refine ⟨c,fun x => ?_⟩
    have t : a.val (b.val.symm (b.val x)) = c • b.val x := e (b.val x)
    rwa [LinearEquiv.symm_apply_apply] at t
  rintro ⟨c,e⟩
  refine ⟨c,fun x => ?_⟩
  change a.val (b.val.symm x) = c • x
  rw [e,LinearEquiv.apply_symm_apply]

end QIso.Supplement
