import Quasigroup.OrientationPolynomial
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.Matrix.Notation

/-! Explicit determinant-one companions of sizes three and four.
The two sizes allow a partition with no divisibility restriction. -/
set_option autoImplicit false
namespace QIso.BlockTest
open Matrix
universe u
variable (K : Type u) [CommRing K]

def three : Matrix (Fin 3) (Fin 3) K :=
  !![0,0,1; 1,0,1; 0,1,0]

def four : Matrix (Fin 4) (Fin 4) K :=
  !![0,0,0,-1; 1,0,0,1; 0,1,0,1+1; 0,0,1,0]

theorem three_det : (three K).det = 1 := by
  simp [three,det_fin_three]

theorem four_det : (four K).det = 1 := by
  norm_num [four,det_succ_row_zero,Fin.sum_univ_succ,det_fin_three,Fin.succAbove,
    Matrix.submatrix]
  rw [if_pos (by decide : (1 : Fin 4) < Fin.succ (2 : Fin 3))]
  rw [show Fin.castSucc (2 : Fin 3) = (2 : Fin 4) by decide]
  simp

set_option maxHeartbeats 500000 in
theorem three_equation : Shape.triple.forward (three K) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Shape.forward,pow_succ,Matrix.mul_apply,Fin.sum_univ_succ,three,Matrix.one_apply]

set_option maxHeartbeats 1800000 in
theorem four_equation : Shape.four.forward (four K) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Shape.forward,pow_succ,Matrix.mul_apply,Fin.sum_univ_succ,four,Matrix.one_apply]

def companion : (a : Shape) → Matrix (Fin a.size) (Fin a.size) K
  | .triple => three K
  | .four => four K

theorem companion_det (a : Shape) : (companion K a).det = 1 := by
  cases a
  · exact three_det K
  exact four_det K

theorem companion_equation (a : Shape) : a.forward (companion K a) = 0 := by
  cases a
  · exact three_equation K
  exact four_equation K

theorem partition {r : ℕ} (h : 6 ≤ r) : ∃ a b : ℕ, r = 3*a+4*b ∧ b ≤ 2 := by
  refine ⟨r/3-r%3,r%3,?_⟩
  omega

end QIso.BlockTest
