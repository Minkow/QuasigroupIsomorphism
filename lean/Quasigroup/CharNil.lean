import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! The nilpotence test used by both proofs. -/
noncomputable section
set_option autoImplicit false
namespace QIso.Multiplicity
open Polynomial
variable {ν : Type*} [Fintype ν] [DecidableEq ν] {F : Type*} [Field F]

theorem pure_power {M : Matrix ν ν F} (unit : M.charpolyRev = 1) :
    M ^ Fintype.card ν = 0 := by
  rw [← Matrix.reverse_charpoly,Polynomial.reverse,M.charpoly_natDegree_eq_dim] at unit
  have eq : M.charpoly = X^(Fintype.card ν) := by
    rw [← sub_eq_zero,← reflect_eq_zero_iff (N := Fintype.card ν),reflect_sub,unit,
      reflect_monomial,revAt_le le_rfl,Nat.sub_self,pow_zero,sub_self]
  have h := M.aeval_self_charpoly
  rwa [eq,map_pow,aeval_X] at h

theorem poly_one {M : Matrix ν ν F} (h : IsNilpotent M) : M.charpolyRev = 1 := by
  have u := Matrix.isUnit_charpolyRev_of_isNilpotent h
  exact (eq_C_of_natDegree_eq_zero (natDegree_eq_zero_of_isUnit u)).trans (by
    rw [coeff_zero_eq_eval_zero,Matrix.eval_charpolyRev,map_one])

theorem all_terms {M : Matrix ν ν F} {d : ℕ} (hd : Fintype.card ν < d)
    (h : X^d ∣ M.charpolyRev - 1) : M.charpolyRev = 1 := by
  apply Polynomial.ext
  intro k
  by_cases e : k < d
  · have a := X_pow_dvd_iff.mp h k e
    rwa [coeff_sub,sub_eq_zero] at a
  have high : M.charpoly.natDegree < k := by
    rw [M.charpoly_natDegree_eq_dim]
    omega
  rw [← Matrix.reverse_charpoly,coeff_reverse,revAt_eq_self_of_lt high,
    coeff_eq_zero_of_natDegree_lt high,coeff_one,if_neg (by omega)]

end QIso.Multiplicity
