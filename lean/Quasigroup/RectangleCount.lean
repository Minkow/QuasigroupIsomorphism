import Quasigroup.RectanglePolar

/-! Compare orders without converting an additive rectangle group
into a subspace over the matrix field. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.SmallIndex
open LinearMap Module
universe u v w t r s
variable {K : Type u} [Field K] {A : Type v} [AddCommGroup A] [Module K A]
    {D : Type w} [AddCommGroup D] [Module K D]
    {B : Type t} [AddCommGroup B] [Module K B]

variable {p : ℕ} [Fact p.Prime] [FiniteDimensional K A] [FiniteDimensional K D]

theorem quotient_count {U V W : Type*} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Finite U] [Finite W] (f : U →+ V) (onto : Function.Surjective f)
    (e : V →+ W) (inj : Function.Injective e) (X : AddSubgroup U) (Y : AddSubgroup W)
    (into : ∀ x ∈ X, e (f x) ∈ Y) : Nat.card V ≤ X.index * Nat.card Y := by
  have h : X ≤ (Y.comap e).comap f := fun x hx => into x hx
  have a := AddSubgroup.index_antitone h
  rw [AddSubgroup.index_comap_of_surjective _ onto] at a
  have b : Nat.card (Y.comap e) ≤ Nat.card Y :=
    Nat.card_le_card_of_injective (fun y : Y.comap e => (⟨e y.val,y.property⟩ : Y))
      (fun _ _ eq => Subtype.ext (inj (congrArg Subtype.val eq)))
  exact (Y.comap e).index_mul_card.symm.trans_le (Nat.mul_le_mul a b)

variable [FiniteDimensional K B] [Finite K]

theorem image_count (y : A →ₗ[K] D)
    (X : AddSubgroup (B →ₗ[K] A)) (Y : AddSubgroup (B →ₗ[K] D))
    (into : ∀ x ∈ X, y.comp x ∈ Y) :
    Nat.card K ^ (finrank K B * finrank K (range y)) ≤ X.index * Nat.card Y := by
  letI : Finite (B →ₗ[K] A) := Module.finite_of_finite K
  letI : Finite (B →ₗ[K] D) := Module.finite_of_finite K
  let f : (B →ₗ[K] A) →+ (B →ₗ[K] range y) :=
    AddMonoidHom.mk' (fun x => y.rangeRestrict.comp x) (fun _ _ => comp_add _ _ _)
  let e : (B →ₗ[K] range y) →+ (B →ₗ[K] D) :=
    AddMonoidHom.mk' (fun x => (range y).subtype.comp x) (fun _ _ => comp_add _ _ _)
  rw [←card_hom]
  apply quotient_count f _ e _ _ _ into
  · have onto : range y.rangeRestrict = ⊤ := by
      apply range_eq_top.mpr
      rintro ⟨_,a,rfl⟩
      exact ⟨a,rfl⟩
    obtain ⟨g,hg⟩ := y.rangeRestrict.exists_rightInverse_of_surjective onto
    intro v
    exact ⟨g.comp v,by
      change y.rangeRestrict.comp (g.comp v) = v
      rw [←comp_assoc,hg,id_comp]⟩
  intro u v h
  exact LinearMap.ext (fun x => Subtype.ext (LinearMap.congr_fun h x))

variable [CharP K p] {ψ : K →+ ZMod p} (one : ψ 1 = 1)
include one

theorem rank_count (X : AddSubgroup (B →ₗ[K] A)) (Y : AddSubgroup (D →ₗ[K] B))
    {Z : AddSubgroup (D →ₗ[K] A)}
    (mult : ∀ x ∈ X, ∀ y ∈ Y, x.comp y ∈ Z) (z : A →ₗ[K] D) (hz : z ∈ polar ψ Z) :
    Nat.card K ^ (finrank K B * finrank K (range z)) ≤ X.index * Y.index := by
  refine (image_count z X (polar ψ Y) ?_).trans (Nat.mul_le_mul_left _ (polar_bound one Y))
  intro x hx y hy
  change ψ (trace K D ((z.comp x).comp y)) = 0
  rw [comp_assoc]
  exact hz (x.comp y) (mult x hx y hy)

end QIso.SmallIndex
