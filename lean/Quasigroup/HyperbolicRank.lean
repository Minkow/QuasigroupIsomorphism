import Quasigroup.HyperbolicGeneration
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! The upper block of a mixed elementary transformation is a determinant-one rank-one update. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Hyperbolic
open Parabolic Matrix
universe u v w z
variable {K : Type u} [Field K] {I : Type v} [Fintype I]
    {s : Shape K} {x y a b u v w z : V I K}
variable {g h : Aut I K} {S : List (V I K)}
variable [DecidableEq I] {r t : I → K}

def block (s : Shape K) (r t : I → K) :=
  1 + replicateCol Unit (-r) * replicateRow Unit (bar s t)

omit [Fintype I] in
theorem entry (s : Shape K) (r t : I → K) (i j : I) :
    block s r t i j = (1 : Matrix I I K) i j + (-r i) * bar s t j := by
  simp [block,Matrix.mul_apply]

theorem det_block (m : s.form (high r) (low t) = 0) :
    (block s r t).det = 1 := by
  rw [low_right] at m
  change r ⬝ᵥ bar s t = 0 at m
  rw [block,det_one_add_replicateCol_mul_replicateRow,dotProduct_neg,dotProduct_comm,
    m,neg_zero,add_zero]

def slide (m : s.form (high r) (low t) = 0) : SpecialLinearGroup I K :=
  ⟨block s r t,det_block m⟩

theorem block_vec (s : Shape K) (r t x : I → K) :
    block s r t *ᵥ x = x + (-(x ⬝ᵥ bar s t)) • r := by
  rw [block,add_mulVec,one_mulVec,←mulVec_mulVec]
  congr 1
  ext i
  simp only [mulVec,dotProduct,replicateCol_apply,replicateRow_apply,Pi.neg_apply,
    Pi.smul_apply,smul_eq_mul,Finset.univ_unique,Finset.sum_singleton]
  rw [neg_mul,neg_mul,mul_comm]
  congr 2
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

end QIso.Hyperbolic

