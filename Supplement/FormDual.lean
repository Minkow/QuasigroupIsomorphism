import Supplement.ProjectiveGenerators

/-!
# Duality for the form groups

The map x ↦ B(x, −) identifies the defining action and the dual with
field part equal to the involution of B. This includes the unitary
case and the polar form of a nonsingular quadratic space in characteristic
two. The subgroup in the latter case still preserves the quadratic form.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement
open Module Subgroup Sesqui
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V] [Finite V]

def pairing (B : Form K V) : V →+ Dual K V where
  toFun := B.right
  map_zero' := LinearMap.ext fun x => B.zero_left x
  map_add' x y := LinearMap.ext fun z => B.add_left x y z

theorem pairing_bijective (B : Form K V) : Function.Bijective (pairing B) := by
  letI : FiniteDimensional K V := Module.Finite.of_finite
  let e := (finBasis K V).toDualEquiv
  letI := Fintype.ofFinite V
  letI := Fintype.ofEquiv V e.toEquiv
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,Fintype.card_congr e.toEquiv⟩
  intro x y h
  apply sub_eq_zero.mp
  apply B.reg
  intro z
  rw [B.sub_left]
  exact sub_eq_zero.mpr (DFunLike.congr_fun h z)

def formDual (B : Form K V) : Coordinates K V K (Dual K V) where
  field := B.σ
  e := AddEquiv.ofBijective (pairing B) (pairing_bijective B)
  scale a x := LinearMap.ext fun y => B.scale_left a x y

theorem dual_by_form {T : Subgroup (V ≃ₗ[K] V)} (B : Form K V) (h : T ≤ B.iso) :
    Carries T.subtype (contragredient T.subtype) 1 := by
  refine ⟨formDual B,fun a => ⟨a,rfl,fun x => LinearMap.ext fun y => ?_⟩⟩
  change B (a.val x) y = B x (a.val.symm y)
  have t : B (a.val x) (a.val (a.val.symm y)) = B x (a.val.symm y) :=
    h a.property x (a.val.symm y)
  rwa [LinearEquiv.apply_symm_apply] at t

omit [Finite V] in
theorem Row.has_form {J : Subgroup (V ≃ₗ[K] V)} {f : Family}
    (h : Row K V J f) (nf : f ≠ .linear) : ∃ B : Form K V, J ≤ B.iso := by
  cases h with
  | linear => exact (nf rfl).elim
  | unitary B _ _ _ => exact ⟨B,le_rfl⟩
  | symplectic B _ _ _ => exact ⟨B,le_rfl⟩
  | odd B _ d _ _ | plus B _ d _ _ | minus B _ d _ _ => exact ⟨B,quadratic_subgroup d⟩

theorem Row.no_dual_needed {J : Subgroup (V ≃ₗ[K] V)} {f : Family}
    (h : Row K V J f) (nf : f ≠ .linear)
    {α : MulAut (↥⁅J,J⁆ ⧸ center ↥⁅J,J⁆)}
    (r : Realizes (⁅J,J⁆ : Subgroup _).subtype α) :
    Carries (⁅J,J⁆ : Subgroup _).subtype (⁅J,J⁆ : Subgroup _).subtype α := by
  rcases r with r|r
  · exact r
  obtain ⟨B,t⟩ := h.has_form nf
  have c := r.comp (dual_by_form B ((commutator_le_self J).trans t))
  rwa [mul_one] at c

end QIso.Supplement
