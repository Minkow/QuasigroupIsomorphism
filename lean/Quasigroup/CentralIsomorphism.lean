import Quasigroup.CentralProjection

/-! The simultaneous intrinsic projection is a ring isomorphism. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.CentralSplit
open MatrixCenter
universe u v w t
variable {A : Type u} [Ring A]

open Congruence.Filtration
variable (F : Type v) [Field F] [Algebra F A]

variable [Finite F] [Finite A]

namespace Shape
variable (D : Shape A)

def compare : (∀ e : Parts F A, algebraAt F e) ≃+* (∀ e : Parts F A, D.block (D.matchPart F e)) :=
  RingEquiv.piCongrRight (D.equiv F)

def reorder : A ≃+* (∀ e : Parts F A, D.block (D.matchPart F e)) :=
  D.E.trans (RingEquiv.piCongrLeft D.block (D.matchPart F)).symm

theorem square (x : A) : D.compare F (joint F x) = D.reorder F x := rfl

include D in
theorem bijective : Function.Bijective (joint F (A := A)) := by
  constructor
  · intro a b h
    apply (D.reorder F).injective
    rw [← D.square F,← D.square F,h]
  intro x
  obtain ⟨a,ha⟩ := (D.reorder F).surjective (D.compare F x)
  exact ⟨a,(D.compare F).injective ((D.square F a).trans ha)⟩

omit [Finite A] in
theorem list_bound (l : List (fixed F ↥(Subalgebra.center F A))) :
    (pieces F l).card ≤ D.n := by
  simpa only [Nat.card_fin] using count F (D.points F) (D.faithful F) l

end Shape
variable (h : Nonempty (Shape A))

include h in
theorem blocks (e : Parts F A) : Simple (algebraAt F e) := h.elim (fun D => D.simple F e)

def decomposition (h : Nonempty (Shape A)) : A ≃+* (∀ e : Parts F A, algebraAt F e) :=
  RingEquiv.ofBijective (joint F) (h.elim (fun D => D.bijective F))

def blockModels (h : Nonempty (Shape A)) :
    A ≃+* (∀ e : Parts F A, Mat (Z (algebraAt F e)) (blocks F h e).size) :=
  (decomposition F h).trans (RingEquiv.piCongrRight (fun e => (blocks F h e).split))

end QIso.CentralSplit
