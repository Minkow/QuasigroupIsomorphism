import Quasigroup.DualEnd
import Quasigroup.WittCharacter
import Quasigroup.TwinTransportSlot

/-!
# Change of scalars for the contragredient action

Composition with a normalized additive character gives the dual over the
prime field. No assumption on divisibility of the extension degree is needed.
In particular, normalization does not divide the field trace by this degree.
-/

noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement
open BlockTest Twins Module
universe u v w

variable {G : Type u} [Group G] {K : Type v} [Field K]
  {X : Type w} [AddCommGroup X] [Module K X] {p : ℕ} [Fact p.Prime]

theorem field_finite (K : Type v) [Field K] (X : Type w) [AddCommGroup X] [Module K X]
    [Nontrivial X] [Finite X] : Finite K := by
  obtain ⟨x,hx⟩ := exists_ne (0 : X)
  exact Finite.of_injective _ (smul_left_injective K hx)

theorem field_characteristic (K : Type v) [Field K] (X : Type w) [AddCommGroup X]
    [Module K X] [Nontrivial X] [Module (ZMod p) X] : CharP K p := by
  obtain ⟨x,hx⟩ := exists_ne (0 : X)
  apply (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr
  apply smul_left_injective K hx
  change (p : K) • x = (0 : K) • x
  rw [Nat.cast_smul_eq_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod p),
    ZMod.natCast_self, zero_smul, zero_smul]

def additive (ρ : G →* (X ≃ₗ[K] X)) : G →* AddAut X where
  toFun g := (ρ g).toAddEquiv
  map_one' := by rw [map_one]; rfl
  map_mul' g h := by rw [map_mul]; rfl

def contragredient (ρ : G →* (X ≃ₗ[K] X)) : G →* (Dual K X ≃ₗ[K] Dual K X) where
  toFun g := (ρ g⁻¹).dualMap
  map_one' := by rw [inv_one, map_one]; rfl
  map_mul' g h := by rw [mul_inv_rev, map_mul]; rfl

variable (X) (χ : K →+ ZMod p)

/-- Precompose the prime-field character with a linear functional. -/
def restrictDual : Dual K X →+ Covector p X where
  toFun f := χ.comp f.toAddMonoidHom
  map_zero' := AddMonoidHom.ext fun _ => map_zero χ
  map_add' f g := AddMonoidHom.ext fun x => map_add χ (f x) (g x)

theorem restrictDual_injective (hχ : χ 1 = 1) : Function.Injective (restrictDual X χ) := by
  intro f g h
  by_contra ne
  obtain ⟨x,hx⟩ := LinearMap.surjective_iff_ne_zero.mpr (sub_ne_zero.mpr ne) 1
  have e := DFunLike.congr_fun (show restrictDual X χ (f - g) = 0 by
    rw [map_sub,h,sub_self]) x
  change χ ((f - g) x) = 0 at e
  rw [hx,hχ] at e
  exact one_ne_zero e

variable [Finite X] [Module (ZMod p) X]

def primeDual (hχ : χ 1 = 1) : Dual K X ≃+ Covector p X := by
  letI : FiniteDimensional K X := Module.Finite.of_finite
  letI : FiniteDimensional (ZMod p) X := Module.Finite.of_finite
  let d := (finBasis K X).toDualEquiv
  let e := (finBasis (ZMod p) X).toDualEquiv.trans (linearize p X (ZMod p)).symm
  let b := d.symm.toEquiv.trans e.toEquiv
  letI := Fintype.ofFinite X
  letI := Fintype.ofEquiv X d.toEquiv
  letI := Fintype.ofEquiv X e.toEquiv
  exact AddEquiv.ofBijective (restrictDual X χ)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨restrictDual_injective X χ hχ, Fintype.card_congr b⟩)

variable {X}

theorem primeDual_action (hχ : χ 1 = 1) (ρ : G →* (X ≃ₗ[K] X)) (g : G) (f : Dual K X) :
    primeDual X χ hχ (contragredient ρ g f) = dualAction p (additive ρ) g (primeDual X χ hχ f) :=
  AddMonoidHom.ext fun _ => rfl

/-- The action on the dual over the matrix field becomes the frozen
prime-field dual action under an additive change of coordinates. -/
theorem dual_coordinates (ρ : G →* (X ≃ₗ[K] X)) [Nontrivial X] :
    ∃ e : Dual K X ≃+ Covector p X, ∀ g f,
      e (contragredient ρ g f) = dualAction p (additive ρ) g (e f) := by
  letI := field_finite K X
  letI : CharP K p := field_characteristic K X
  letI := ZMod.algebra K p
  letI : FiniteDimensional (ZMod p) K := Module.Finite.of_finite
  exact ⟨primeDual X (Polar.character p K) (Polar.character_one p K),
    primeDual_action _ (Polar.character_one p K) ρ⟩

end QIso.Supplement
