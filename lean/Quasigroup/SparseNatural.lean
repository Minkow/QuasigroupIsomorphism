import Quasigroup.SparsePrefix

/-! The single residual relation is equivariant, including when the two sides use different enumerations and only the sets of centers agree. -/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise
namespace QIso.Sparse
open Energy Finset Fourier
universe u v w t
variable {A : Type u} [AddCommGroup A] [Fintype A] {B : Type v} [AddCommGroup B] [Fintype B]
  (R : A → Finset B)
variable (M : Finset (A →+ B)) (τ : ℝ)
variable {X : Type w} [AddCommGroup X] {Y : Type t} [AddCommGroup Y]
  (T : X → Finset Y) (N : Finset (X →+ Y)) (e : A ≃+ X) (d : B ≃+ Y)

def push : (A →+ B) ≃ (X →+ Y) where
  toFun U := d.toAddMonoidHom.comp (U.comp e.symm.toAddMonoidHom)
  invFun V := d.symm.toAddMonoidHom.comp (V.comp e.toAddMonoidHom)
  left_inv U := by ext; simp
  right_inv V := by ext; simp

omit [Fintype A] [Fintype B] in
theorem commute (x : A) (U : A →+ B) : push e d U (e x) = d (U x) := by
  simp [push]

omit [Fintype A] [Fintype B] in
theorem equivariant (v : ∀ x, carries d.toEquiv (R x) (T (e x)))
    (u : carries (push e d) M N) (x : A) : pending T N (e x) ↔ pending R M x := by
  constructor
  · rintro ⟨y,h,w⟩
    obtain ⟨z,rfl⟩ := d.surjective y
    refine ⟨z,(v x z).mp h,?_⟩
    intro U i eq
    exact w _ ((u U).mpr i) ((commute e d x U).trans (congrArg d eq))
  rintro ⟨y,h,w⟩
  refine ⟨d y,(v x y).mpr h,?_⟩
  intro U i eq
  obtain ⟨V,rfl⟩ := (push e d).surjective U
  rw [commute] at eq
  exact w V ((u V).mp i) (d.injective eq)

end QIso.Sparse

