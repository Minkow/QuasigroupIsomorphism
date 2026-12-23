import Quasigroup.SingularSearch
import Mathlib.Data.Nat.Sqrt

/-! Neither the matrix size nor a matrix model is needed to run
the singular element construction. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.CyclicMatrix
open Module CommutativeScan
universe u v w

def order (K A : Type*) [Field K] [Ring A] [Algebra K A] := Nat.sqrt (finrank K A)

def findDivisor (K A : Type u) [Field K] [Finite K] [Ring A] [Finite A] [Algebra K A]
    [Nontrivial A] : A :=
  let m := order K A
  run m.log2 K A m

section
variable {K : Type u} {A : Type w} [Field K] [Finite K] [Ring A] [Finite A] [Algebra K A] [Nontrivial A]
    {V : Type v} [AddCommGroup V] [Module K V] [Finite V] [Nontrivial V]
    (E : A ≃ₐ[K] End K V)
include E

omit [Finite K] [Finite A] [Nontrivial V] [Nontrivial A] in
theorem read_order : order K A = finrank K V := by
  letI : FiniteDimensional K V := Module.Finite.of_finite
  rw [order,E.toLinearEquiv.finrank_eq]
  change Nat.sqrt (finrank K (V →ₗ[K] V)) = _
  rw [finrank_linearMap,Nat.sqrt_eq]

end

variable {K A : Type u} [Field K] [Finite K] [Ring A] [Finite A] [Algebra K A] [Nontrivial A]
    {V : Type v} [AddCommGroup V] [Module K V] [Finite V] [Nontrivial V]
    (E : A ≃ₐ[K] End K V)
include E

theorem divisor (big : 1 < finrank K V) :
    findDivisor K A ≠ 0 ∧ ¬IsUnit (findDivisor K A) := by
  rw [findDivisor,read_order E]
  exact correct E _ _ rfl big Nat.lt_log2_self

end QIso.CyclicMatrix
