import Quasigroup.FiniteQuotient

/-! Maps to the simple matrix rings and to the corresponding
endomorphism rings. Both versions have exactly the computed kernel. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.DirectRadical.Presentation
open Module
universe u
variable {R : Type u} [Ring R] (D : Presentation R)

abbrev A (i : Fin D.count) := Matrix (Fin (D.size i)) (Fin (D.size i)) (D.K i)
abbrev V (i : Fin D.count) := Fin (D.size i) → D.K i

def π : R →+* (∀ i, D.A i) := D.eqv.toRingHom.comp (Ideal.Quotient.mk _)

theorem onto : Function.Surjective D.π := D.eqv.surjective.comp Ideal.Quotient.mk_surjective

theorem kernel (x : R) : D.π x = 0 ↔ x ∈ Ring.jacobson R := by
  change D.eqv _ = 0 ↔ _
  rw [map_eq_zero_iff _ D.eqv.injective,Ideal.Quotient.eq_zero_iff_mem]

def entry (i : Fin D.count) : R →+* D.A i := (Pi.evalRingHom _ i).comp D.π

theorem covers (i : Fin D.count) : Function.Surjective (D.entry i) := by
  intro a
  obtain ⟨x,h⟩ := D.onto (Function.update 0 i a)
  refine ⟨x,?_⟩
  change D.π x i = a
  rw [h,Function.update_self]

def endEquiv : (∀ i, D.A i) ≃+* (∀ i, End (D.K i) (D.V i)) :=
  RingEquiv.piCongrRight (fun _ => Matrix.toLinAlgEquiv'.toRingEquiv)

def proj : R →+* (∀ i, End (D.K i) (D.V i)) := D.endEquiv.toRingHom.comp D.π

theorem surj : Function.Surjective D.proj := D.endEquiv.surjective.comp D.onto

theorem exact (x : R) : D.proj x = 0 ↔ x ∈ Ring.jacobson R := by
  change D.endEquiv (D.π x) = 0 ↔ _
  rw [map_eq_zero_iff _ D.endEquiv.injective,D.kernel]

theorem nil [Finite R] (x : R) (h : D.proj x = 0) : IsNilpotent x :=
  jac_nil ((mem_jac x).mpr ((D.exact x).mp h))

end QIso.DirectRadical.Presentation
