import Supplement.ClassicalParameters
import Supplement.FullTransport
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Changing the field and coordinates of a full group

The coordinate changes used for forms transport the defining data along
with the vectors. In particular a field automorphism need not preserve a
chosen polynomial for a nonsplit quadratic space.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement
open Module Subgroup Sesqui
universe u v
variable {K V : Type u} [Field K] [AddCommGroup V] [Module K V]
  {L W : Type v} [Field L] [AddCommGroup W] [Module L W]

structure Coordinates (K V : Type u) (L W : Type v) [Field K] [AddCommGroup V] [Module K V]
    [Field L] [AddCommGroup W] [Module L W] where
  field : K ≃+* L
  e : V ≃+ W
  scale : ∀ (a : K) x, e (a • x) = field a • e x

theorem equal_fields [Finite K] [Finite L] (eq : Nat.card K = Nat.card L) : Nonempty (K ≃+* L) := by
  letI := Fintype.ofFinite K
  letI := Fintype.ofFinite L
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at eq
  exact ⟨FiniteField.ringEquivOfCardEq eq⟩

def matchingBasis [Finite V] [Finite W] (τ : K ≃+* L)
    (eq : finrank K V = finrank L W) : Coordinates K V L W := by
  letI : FiniteDimensional K V := Module.Finite.of_finite
  letI : FiniteDimensional L W := Module.Finite.of_finite
  let b := ((finBasis K V).reindex (finCongr eq)).equivFun
  let d := (finBasis L W).equivFun
  let e : V ≃+ W := {
    toFun := fun x => d.symm fun j => τ (b x j)
    invFun := fun y => b.symm fun j => τ.symm (d y j)
    left_inv := fun x => by simp
    right_inv := fun y => by simp
    map_add' := fun x y => by
      apply d.injective
      simp only [map_add, d.apply_symm_apply, Pi.add_apply]
      rfl }
  refine ⟨τ,e,fun c x => d.injective ?_⟩
  change d (d.symm (fun j => τ (b (c • x) j))) =
    d (τ c • d.symm (fun j => τ (b x j)))
  rw [d.apply_symm_apply,map_smul,map_smul,d.apply_symm_apply]
  ext j
  exact map_mul τ c (b x j)

namespace Coordinates
variable (C : Coordinates K V L W)

def symm : Coordinates L W K V where
  field := C.field.symm
  e := C.e.symm
  scale a y := by
    apply C.e.injective
    rw [C.e.apply_symm_apply,C.scale,C.field.apply_symm_apply,C.e.apply_symm_apply]

def move (f : V ≃ₗ[K] V) : W ≃ₗ[L] W :=
  (conjugate C.e f.toAddEquiv).toLinearEquiv (by
    intro a y
    obtain ⟨c,rfl⟩ := C.field.surjective a
    obtain ⟨x,rfl⟩ := C.e.surjective y
    rw [← C.scale,conjugate_apply,conjugate_apply]
    change C.e (f (c • x)) = C.field c • C.e (f x)
    rw [map_smul,C.scale])

theorem move_apply (f : V ≃ₗ[K] V) (x : V) : C.move f (C.e x) = C.e (f x) :=
  conjugate_apply C.e f.toAddEquiv x

theorem move_surjective : Function.Surjective C.move := by
  intro g
  refine ⟨C.symm.move g,LinearEquiv.ext fun y => ?_⟩
  obtain ⟨x,rfl⟩ := C.e.surjective y
  rw [C.move_apply]
  have h := C.symm.move_apply g (C.e x)
  change C.symm.move g (C.e.symm (C.e x)) = C.e.symm (g (C.e x)) at h
  rw [C.e.symm_apply_apply] at h
  rw [h,C.e.apply_symm_apply]

include C in
theorem common {J : Subgroup (V ≃ₗ[K] V)} {D : Subgroup (W ≃ₗ[L] W)}
    (h : ∀ f, f ∈ J ↔ C.move f ∈ D) : inCommon J D := by
  refine ⟨C.e,le_antisymm ?_ ?_⟩
  · rintro _ ⟨_,⟨f,hf,rfl⟩,rfl⟩
    exact ⟨C.move f,(h f).mp hf,rfl⟩
  rintro _ ⟨g,hg,rfl⟩
  obtain ⟨f,rfl⟩ := C.move_surjective g
  exact ⟨_,⟨f,(h f).mpr hg,rfl⟩,rfl⟩

theorem linear [Finite K] [Finite L] [Finite V] [Finite W]
    (fields : Nat.card K = Nat.card L) (degree : finrank K V = finrank L W) :
    inCommon (⊤ : Subgroup (V ≃ₗ[K] V)) (⊤ : Subgroup (W ≃ₗ[L] W)) := by
  obtain ⟨τ⟩ := equal_fields fields
  exact (matchingBasis τ degree).common (fun _ => iff_of_true (mem_top _) (mem_top _))

theorem forms {B : Form K V} {D : Form L W} {c : L} (nz : c ≠ 0)
    (hit : ∀ x y, D (C.e x) (C.e y) = c * C.field (B x y)) :
    inCommon B.iso D.iso := by
  apply C.common
  intro f
  constructor
  · intro h u v
    obtain ⟨x,rfl⟩ := C.e.surjective u
    obtain ⟨y,rfl⟩ := C.e.surjective v
    rw [C.move_apply,C.move_apply,hit,hit,h x y]
  intro h x y
  have z : D (C.move f (C.e x)) (C.move f (C.e y)) = D (C.e x) (C.e y) := h _ _
  rw [C.move_apply,C.move_apply,hit,hit] at z
  exact C.field.injective (mul_left_cancel₀ nz z)

theorem quadratic {q : V → K} {r : W → L} {c : L} (nz : c ≠ 0)
    (hit : ∀ x, r (C.e x) = c * C.field (q x)) :
    inCommon (quadraticGroup K q) (quadraticGroup L r) := by
  apply C.common
  intro f
  constructor
  · intro h y
    obtain ⟨x,rfl⟩ := C.e.surjective y
    rw [C.move_apply,hit,hit,h x]
  intro h x
  have z : r (C.move f (C.e x)) = r (C.e x) := h _
  rw [C.move_apply,hit,hit] at z
  exact C.field.injective (mul_left_cancel₀ nz z)

end Coordinates
end QIso.Supplement
