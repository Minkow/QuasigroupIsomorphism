import Supplement.PrimeDual
import Quasigroup.TwinProjective

/-!
# From agreement on lines to the additive centralizer

The scalar in a projective comparison can initially depend on the vector.
Linearity forces a single scalar on the whole space, in every characteristic.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement
open Twins Module Subgroup
universe u v w t i
variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]
    {W : Type w} [AddCommGroup W] [Module K W]

/-- A linear map which preserves all one-dimensional spaces is scalar.
The assertion includes zero and one-dimensional spaces. -/
theorem scalar_of_lines (K : Type u) [Field K] [Module K V] (f : V →+ V)
    (lin : ∀ (a : K) x, f (a • x) = a • f x)
    (lines : ∀ x, ∃ c : K, f x = c • x) :
    ∃ c : K, ∀ x, f x = c • x := by
  by_cases nz : ∃ x : V, x ≠ 0
  · obtain ⟨x,hx⟩ := nz
    obtain ⟨a,ha⟩ := lines x
    refine ⟨a,fun y => ?_⟩
    by_cases h : ∃ c : K, y = c • x
    · obtain ⟨c,rfl⟩ := h
      rw [lin,ha,smul_comm]
    obtain ⟨b,hb⟩ := lines y
    obtain ⟨d,hd⟩ := lines (x + y)
    have eq : (b-d) • y = (d-a) • x := by
      rw [map_add,ha,hb,smul_add] at hd
      rw [sub_smul,sub_smul,sub_eq_sub_iff_add_eq_add,add_comm,hd,add_comm]
    have b_eq : b = d := by
      by_contra ne
      exact h ⟨(b-d)⁻¹ * (d-a), by
        rw [mul_smul, ← eq, inv_smul_smul₀ (sub_ne_zero.mpr ne)]⟩
    rw [← b_eq,sub_self,zero_smul] at eq
    have e : b = a := sub_eq_zero.mp ((smul_eq_zero.mp eq.symm).resolve_right hx)
    exact hb.trans (congrArg (· • y) e)
  push Not at nz
  exact ⟨0,fun x => by rw [nz x,map_zero,smul_zero]⟩

variable {A : Type t} [Group A] {B : Type i} [Group B]

/-- Semilinear transport on the matrix space, expressed without a choice
of a scalar representative for any of the projective matrices. -/
def OnLines (ρ : A →* (V ≃ₗ[K] V)) (σ : B →* (W ≃ₗ[K] W))
    (α : (A ⧸ center A) ≃* (B ⧸ center B)) : Prop :=
  ∃ (τ : K ≃+* K) (e : V ≃+ W), (∀ (c : K) x, e (c • x) = τ c • e x) ∧
    ∀ a b, α (QuotientGroup.mk a) = QuotientGroup.mk b →
      ∀ x, ∃ c : K, e (ρ a x) = c • σ b (e x)

theorem OnLines.projective {ρ : A →* (V ≃ₗ[K] V)} {σ : B →* (W ≃ₗ[K] W)}
    {α : (A ⧸ center A) ≃* (B ⧸ center B)} (h : OnLines ρ σ α) :
    Projective (additive ρ) (additive σ) α := by
  obtain ⟨τ,e,semi,matchLine⟩ := h
  refine ⟨e,fun a b ab => ?_⟩
  let f := (additive σ b)⁻¹ * across e (additive ρ) a
  have value (x : V) : f (e x) = (σ b).symm (e (ρ a x)) := by
    change (σ b).symm (e (ρ a (e.symm (e x)))) = _
    rw [e.symm_apply_apply]
  have lin (c : K) (y : W) : f (c • y) = c • f y := by
    obtain ⟨x,rfl⟩ := e.surjective y
    obtain ⟨d,rfl⟩ := τ.surjective c
    rw [←semi,value,value,map_smul,semi,map_smul]
  have lines (y : W) : ∃ c : K, f y = c • y := by
    obtain ⟨x,rfl⟩ := e.surjective y
    obtain ⟨c,hc⟩ := matchLine a b ab x
    exact ⟨c, by rw [value,hc,map_smul,LinearEquiv.symm_apply_apply]⟩
  obtain ⟨c,hc⟩ := scalar_of_lines K f.toAddMonoidHom lin lines
  intro g
  apply AddEquiv.ext
  intro y
  change f.toAddMonoidHom (σ g y) = σ g (f.toAddMonoidHom y)
  rw [hc,hc,map_smul]

end QIso.Supplement
