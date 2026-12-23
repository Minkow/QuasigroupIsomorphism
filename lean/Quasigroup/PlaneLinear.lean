import Quasigroup.PlaneMatrices
import Mathlib.Tactic.FinCases

/-! One two-plane matrix for each characteristic. In characteristic
two the second plane of each four-block uses the inverse rotation. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Planes
universe u v w z
variable {I : Type u} {K : Type v}

namespace PlanarSL
open Matrix
variable {D : Type w} [Fintype D] [DecidableEq D] [Field K]

def minus (K : Type v) [Field K] : Small K :=
  ⟨-1,by rw [det_neg,det_one,Fintype.card_fin]; simp⟩

def cycle (K : Type v) [Field K] : Small K :=
  ⟨!![0,-1;1,-1],by simp [det_fin_two]⟩

theorem twice (K : Type v) [Field K] : minus K*minus K = 1 := by
  apply Subtype.ext
  change (-1 : Matrix (Fin 2) _ K)*(-1) = 1
  simp

theorem thrice (K : Type v) [Field K] : cycle K*cycle K*cycle K = 1 := by
  apply SpecialLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [SpecialLinearGroup.coe_mul,cycle,Matrix.mul_apply,Fin.sum_univ_two]

def turn (K : Type v) [Field K] (p : ℕ) : Small K :=
  if p = 2 then cycle K else minus K

variable [Fintype I] [DecidableEq I]

def test (K : Type v) [Field K] (p : ℕ) (i : I) : SL K (PairIndex I) :=
  (single (true,i) (turn K p))⁻¹ * single (false,i) (turn K p)

def system (K : Type v) [Field K] (I : Type u) [Fintype I] [DecidableEq I] (p : ℕ) :
    System (test (I := I) K p) p where
  half i := single i (turn K p)
  axes i j := together _ _ _
  swaps σ := ⟨exchange K σ,fun i => swap σ _ i⟩
  law := by
    by_cases h : p = 2
    · right
      refine ⟨by omega,fun i => ?_⟩
      rw [turn,if_pos h,←map_mul,←map_mul,thrice,map_one]
    left
    refine ⟨Ne.symm h,fun i => ?_⟩
    rw [turn,if_neg h,←map_mul,twice,map_one]
  whole i := by rw [test,mul_inv_cancel_left]

end PlanarSL
end QIso.Planes
