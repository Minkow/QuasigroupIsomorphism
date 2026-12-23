import Quasigroup.FiniteJacobson
import Mathlib.RingTheory.LittleWedderburn
import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import Mathlib.RingTheory.Artinian.Module
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! The existence part of the finite quotient computation. We keep
the separate fields and the quotient map, including the precise
kernel, as data. This statement has no bit-complexity assertion. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.DirectRadical
universe u

structure Presentation (R : Type u) [Ring R] where
  count : ℕ
  K : Fin count → Type u
  size : Fin count → ℕ
  fields : ∀ i, Field (K i)
  finite : ∀ i, Finite (K i)
  positive : ∀ i, NeZero (size i)
  eqv : (R ⧸ Ring.jacobson R) ≃+* (∀ i, Matrix (Fin (size i)) (Fin (size i)) (K i))

attribute [instance] Presentation.fields Presentation.finite Presentation.positive

theorem present (R : Type u) [Ring R] [Finite R] : Nonempty (Presentation R) := by
  letI : IsArtinianRing R := isArtinian_of_finite
  obtain ⟨n,D,d,inst,hd,⟨e⟩⟩ :=
    IsSemisimpleRing.exists_ringEquiv_pi_matrix_divisionRing (R ⧸ Ring.jacobson R)
  letI : Finite (R ⧸ Ring.jacobson R) :=
    Finite.of_surjective (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective
  letI finite : ∀ i, Finite (D i) := by
    intro i
    let f := fun x : R ⧸ Ring.jacobson R => e x i 0 0
    apply Finite.of_surjective f
    intro z
    obtain ⟨r,hr⟩ := e.surjective (fun j _ _ => Function.update (fun _ => 0) i z j)
    exact ⟨r,by simp [f,hr]⟩
  exact ⟨⟨n,D,d,fun i => littleWedderburn (D i),finite,hd,e⟩⟩

end QIso.DirectRadical
