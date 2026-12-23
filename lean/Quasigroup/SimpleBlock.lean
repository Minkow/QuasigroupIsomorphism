import Quasigroup.BlockCenter

/-! Compute a square matrix model over the intrinsic center using
only the proposition that the input is a simple matrix algebra. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.MatrixCenter
open Module Matrix
universe u v w
variable {A : Type u} [Ring A] {K : Type v} [Field K]
    {n : ℕ} [NeZero n]

def Simple (A : Type u) [Ring A] : Prop :=
  ∃ (K : Type u) (_ : Field K) (n : ℕ), 0 < n ∧ Nonempty (A ≃+* Mat K n)

namespace Simple
variable (h : Simple A)
include h

theorem nontrivial : Nontrivial A := by
  obtain ⟨K,f,m,pos,⟨e⟩⟩ := h
  letI : NeZero m := ⟨pos.ne'⟩
  exact e.symm.injective.nontrivial

theorem center : IsField (Z A) := by
  obtain ⟨K,f,m,pos,⟨e⟩⟩ := h
  letI : NeZero m := ⟨pos.ne'⟩
  exact field e

def size : ℕ :=
  letI := h.center.toField
  CyclicMatrix.order (Z A) A

theorem model :
    letI := h.center.toField
    0 < h.size ∧ Nonempty (Mat (Z A) h.size ≃ₐ[Z A] A) := by
  obtain ⟨K,f,m,pos,⟨e⟩⟩ := h
  letI : NeZero m := ⟨pos.ne'⟩
  letI := (field e).toField
  have b := (own e).symm
  have s : CyclicMatrix.order (Z A) A = m := by
    rw [CyclicMatrix.order,MatrixModule.square ⟨b⟩,Nat.sqrt_eq]
  change 0 < CyclicMatrix.order (Z A) A ∧
    Nonempty (Mat (Z A) (CyclicMatrix.order (Z A) A) ≃ₐ[Z A] A)
  rw [s]
  exact ⟨pos,⟨b⟩⟩

def split [Finite A] : A ≃+* Mat (Z A) h.size := by
  letI := h.nontrivial
  letI := h.center.toField
  letI : NeZero h.size := ⟨h.model.1.ne'⟩
  exact (MatrixModule.split h.model.2).toRingEquiv

end Simple
end QIso.MatrixCenter
