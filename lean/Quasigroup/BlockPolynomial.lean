import Quasigroup.FirstCoefficient
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! The reverse characteristic polynomial along a triangular
flag and its grouping by repeated simple blocks. Empty fibres
contribute one. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Multiplicity
open Polynomial Finset
universe u v w
variable {p : ℕ} [Fact p.Prime] {ι : Type u} [DecidableEq ι] [Fintype ι]
    {ν : Type v} [Fintype ν] [DecidableEq ν] {n : ℕ} {b : ν → Fin n}

def copies (t : Fin n → ι) (j : ι) := (univ.filter (fun k => t k = j)).card

def live (p i : ℕ) (m : ι → ℕ) := univ.filter (fun j => p^i ∣ m j)

theorem by_flag {K : Type w} [CommRing K] {M : Matrix ν ν K} (h : M.BlockTriangular b) :
    M.charpolyRev = ∏ j, (M.toSquareBlock b j).charpolyRev := by
  have tri : ((1 : Matrix ν ν K[X]) - (X : K[X]) • M.map C).BlockTriangular b := by
    apply Matrix.blockTriangular_one.sub
    intro i j lt
    rw [Matrix.smul_apply,Matrix.map_apply,h lt,map_zero,smul_zero]
  rw [Matrix.charpolyRev,tri.det_fintype]
  apply prod_congr rfl
  intro j _
  apply congrArg Matrix.det
  ext x y
  simp [Matrix.toSquareBlock_def,Matrix.one_apply,Subtype.ext_iff]

section
variable (t : Fin n → ι)

theorem grouped {K : Type w} [CommRing K] {M : Matrix ν ν K} (h : M.BlockTriangular b)
    (f : ι → K[X]) (at_block : ∀ a, (M.toSquareBlock b a).charpolyRev = f (t a)) :
    M.charpolyRev = ∏ j, (f j)^(copies t j) := by
  rw [by_flag h]
  simp_rw [at_block]
  have z := prod_fiberwise_of_maps_to' (s := univ) (t := univ) (g := t) (fun _ _ => mem_univ _) f
  simpa only [prod_const,copies] using z.symm

theorem visible {M : Matrix ν ν (ZMod p)} (h : M.BlockTriangular b)
    (f : ι → (ZMod p)[X]) (at_block : ∀ a, (M.toSquareBlock b a).charpolyRev = f (t a))
    (first : ∀ j, (f j).coeff 0 = 1) (i : ℕ)
    (off : ∀ j, ¬p^i ∣ copies t j → f j = 1) :
    M.charpolyRev.coeff (p^i) = ∑ j ∈ live p i (copies t),
      ((copies t j / p^i : ℕ) : ZMod p) * (f j).coeff 1 := by
  rw [grouped t h f at_block]
  have e : ∏ j ∈ live p i (copies t), f j ^ copies t j = ∏ j, f j ^ copies t j := by
    apply prod_subset (subset_univ _)
    intro j hj miss
    rw [off j (fun d => miss (mem_filter.mpr ⟨hj,d⟩)),one_pow]
  rw [← e]
  exact coefficient f _ _ (fun j _ => first j) _ (fun _ hj => (mem_filter.mp hj).2)

end
end QIso.Multiplicity
