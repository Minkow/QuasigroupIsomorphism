import Quasigroup.DirectScan
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! The numerical linear system at the current basis. It is symmetric,
including when the characteristic divides some multiplicities. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.DirectRadical
open Polynomial Multiplicity
universe u w
variable {R : Type u} [Ring R] {ν : Type w} [Fintype ν] [DecidableEq ν]
    {p : ℕ} [Fact p.Prime] (ρ : R →+* Matrix ν ν (ZMod p)) [Module (ZMod p) R]

open Module
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def coefficients (i : ℕ) {S : Submodule (ZMod p) R} (b : Basis ι (ZMod p) S) :
    Matrix ι ι (ZMod p) :=
  Matrix.of fun j k => (ρ ((b k).val * (b j).val)).charpolyRev.coeff (p^i)

omit [Fintype ι] [DecidableEq ι] in
theorem symmetric (i : ℕ) {S : Submodule (ZMod p) R} (b : Basis ι (ZMod p) S) :
    (coefficients ρ i b).transpose = coefficients ρ i b := by
  ext j k
  rw [Matrix.transpose_apply,coefficients,Matrix.of_apply,Matrix.of_apply,cycle]

theorem multiply (i : ℕ) (b : Basis ι (ZMod p) (survivors ρ i)) (u : ι → ZMod p) (j : ι) :
    Matrix.toLin' (coefficients ρ i b) u j =
    pairing ρ i (b.equivFun.symm u) (b j) := by
  rw [Matrix.toLin'_apply,Basis.equivFun_symm_apply,← LinearMap.flip_apply,map_sum]
  change (∑ k, coefficients ρ i b j k * u k) = _
  apply Fintype.sum_congr
  intro k
  rw [map_smul,smul_eq_mul,mul_comm]
  rfl

theorem numerical (i : ℕ) (b : Basis ι (ZMod p) (survivors ρ i)) (u : ι → ZMod p) :
    u ∈ LinearMap.ker (Matrix.toLin' (coefficients ρ i b)) ↔
    (b.equivFun.symm u).val ∈ survivors ρ (i+1) := by
  rw [LinearMap.mem_ker,within ρ i _ _ b.span_eq]
  constructor
  · rintro h _ ⟨j,rfl⟩
    exact (multiply ρ i b u j).symm.trans (congrFun h j)
  intro h
  funext j
  exact (multiply ρ i b u j).trans (h _ (Set.mem_range_self j))

end QIso.DirectRadical
