import Quasigroup.ParaScalar

/-! A common scalar is forced by the two slides and connectivity of
ordered pairs. Only the prime-field additive structure was available initially. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Parabolic
open Matrix
universe u v w r
variable {K : Type u} [Field K] {I : Type v} [DecidableEq I]
    {i j k l a b : I} {x y t : K}

open Side
variable {s : Shape K} {d e : Side}

variable {F : Matrix I I K → Op I K}

variable [Fintype I] (h : Rule s (turn .pos .neg s) F)

variable (large : 5 ≤ Fintype.card I)
include h large

theorem uniform (ij : i ≠ j) (kl : k ≠ l) (z u : K) :
    sample s F i j z u = sample s F k l z u := by
  obtain ⟨a,aj,al,_⟩ := vacant large j l j l
  rw [←left_same h ij aj,←left_same h kl al,right_same h aj al.symm]

theorem sample_one (ij : i ≠ j) (z u : K) :
    sample s F i j z u = z * u * sample s F i j 1 1 := by
  obtain ⟨k,ki,kj,_⟩ := vacant large i j i j
  have l (z u : K) : sample s F i j z u = z * sample s F i j 1 u := by
    rw [←left_same h ij kj z u]
    simpa only [mul_one] using left_scalar h ij ki kj z 1 u
  have r : sample s F i j u 1 = sample s F i j 1 u := by
    rw [←right_same h ij ki u 1]
    simpa only [one_mul,mul_one,s.invol] using right_scalar h ij ki kj (s.σ u) 1 1
  rw [l z u,←r,l u 1,mul_assoc]

theorem scalar_exists :
    ∃ c : K, ∀ i j, i ≠ j → ∀ z u, sample s F i j z u = c*(z*u) := by
  have pos : 0 < Fintype.card I := lt_of_lt_of_le (by decide) large
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp pos
  obtain ⟨j,ji,_⟩ := vacant large i i i i
  refine ⟨sample s F i j 1 1,?_⟩
  intro a b ab z u
  rw [uniform h large ab ji.symm,sample_one h large ji.symm,mul_comm]

end QIso.Parabolic
