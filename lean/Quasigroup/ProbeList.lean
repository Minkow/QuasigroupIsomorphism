import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Algebra.Field.ZMod

/-! A single sequence of tests for both radical computations. -/
noncomputable section
set_option autoImplicit false
namespace QIso.Multiplicity
variable {R : Type*} [Ring R] {ν : Type*} [Fintype ν] [DecidableEq ν]

def scan (p : ℕ) (act : R →+* Matrix ν ν (ZMod p)) (Y : Set R) : ℕ → Set R
  | 0 => Set.univ
  | i+1 => {x | x ∈ scan p act Y i ∧ ∀ y ∈ Y, (act (x*y)).charpolyRev.coeff (p^i) = 0}

end QIso.Multiplicity
