import Quasigroup.Marker

/-! When conjugation has no fixed point besides the identity,
u ↦ s u s⁻¹ u⁻¹ is onto. This supplies the character condition
for the linear remainder without computing an abelianization. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Moving
open Gluing Module
universe u v w i
variable {p : ℕ} [Fact p.Prime] {G : Type u} [Group G]
  {V : Type v} [AddCommGroup V] [Module (ZMod p) V] [DistribMulAction G V]

variable {b : ℕ} {E : AddSubgroup V}
variable {H P : Subgroup G} {s : G}

variable {A : Type i} [Group A]

theorem commutators [Finite A] (τ : A →* A) (free : ∀ a, τ a = a → a = 1) :
    Function.Surjective (fun a => τ a * a⁻¹) := by
  apply Finite.surjective_of_injective
  intro x y e
  change τ x * x⁻¹ = τ y * y⁻¹ at e
  have eq : τ (y⁻¹*x) = y⁻¹*x := by
    rw [map_mul,map_inv,inv_mul_eq_iff_eq_mul,← mul_assoc,← e,inv_mul_cancel_right]
  exact (inv_mul_eq_one.mp (free _ eq)).symm

theorem no_char [Finite A] (τ : A →* A) (free : ∀ a, τ a = a → a = 1)
    (f : A → ZMod p) (law : Homogeneous f) (fixed : ∀ a, f (τ a) = f a) :
    ∀ a, f a = 0 := by
  have h := law 1 1
  rw [one_mul] at h
  have e : f 1 = 0 := (add_left_cancel ((add_zero _).trans h)).symm
  intro a
  obtain ⟨x,rfl⟩ := commutators τ free a
  rw [law,fixed,← law,mul_inv_cancel,e]

def rotation (s : G) (P : Subgroup G) (stable : ∀ u ∈ P, s*u*s⁻¹ ∈ P) : P →* P :=
  ((MulAut.conj s).toMonoidHom.comp P.subtype).codRestrict P fun u => stable _ u.property

def fixedFree [Finite P] (power : IsPGroup p P)
    (stable : ∀ u ∈ P, s*u*s⁻¹ ∈ P)
    (free : ∀ u ∈ P, s*u = u*s → u = 1)
    (commutes : ∀ h : H, s*h.val = h.val*s)
    (normalizes : ∀ h ∈ H, ∀ u ∈ P, h*u*h⁻¹ ∈ P) : Marker p H P s := by
  let τ := rotation s P stable
  have e (u : P) : s*u.val = (τ u).val*s :=
    (inv_mul_cancel_right (s*u.val) s).symm
  refine ⟨power,τ,e,no_char τ ?_,commutes,?_⟩
  · intro u h
    exact Subtype.ext (free _ u.property (by rw [e u,h]))
  intro h u
  refine ⟨⟨_,normalizes _ (H.inv_mem h.property) _ u.property⟩,?_⟩
  change u.val*h.val = h.val*(h.val⁻¹*u.val*(h.val⁻¹)⁻¹)
  rw [inv_inv,← mul_assoc,mul_inv_cancel_left]

end QIso.Moving
