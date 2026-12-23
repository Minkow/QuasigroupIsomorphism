import Quasigroup.ParaOperator

/-! Sliding either index gives the two scalar identities. No extension
field linearity of the original endomorphism is assumed. -/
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

omit [Fintype I] in
def sample (s : Shape K) (F : Matrix I I K → Op I K) (i j : I) (z u : K) :=
  F (s.pair i j z) (Pi.single j u) i

include h
theorem left_scalar (ij : i ≠ j) (ki : k ≠ i) (kj : k ≠ j) (t z u : K) :
    sample s F k j (t*z) u = t * sample s F i j z u := by
  have a := congrArg (entry k j u) (h.left ij ki t z)
  rw [map_add] at a
  change _ + _ = turn .pos .neg s k i t _ (Pi.single j u) k at a
  rw [turn_apply,Side.fixed .neg s _ _ kj,vec_apply,dst,src,coeff,Pi.add_apply,Pi.single_eq_same] at a
  exact add_left_cancel a

theorem right_scalar (ij : i ≠ j) (ki : k ≠ i) (kj : k ≠ j) (t z u : K) :
    sample s F i k (z*s.σ t) u = sample s F i j z (s.σ t*u) := by
  have a := congrArg (entry i k u) (h.right ij kj t z)
  rw [map_add] at a
  change _ + _ = turn .pos .neg s k j t _ (Pi.single k u) i at a
  have e : Side.neg.vec s k j (-t) (Pi.single k u) =
      Pi.single k u + Pi.single j (s.σ t*u) := by
    simp only [vec_apply,dst,src,coeff,map_neg,neg_neg,Pi.single_eq_same]
  rw [turn_apply,Side.away .pos s _ _ ki.symm,e,map_add,Pi.add_apply] at a
  exact add_left_cancel a

theorem left_same (ij : i ≠ j) (kj : k ≠ j) (z u : K) :
    sample s F k j z u = sample s F i j z u := by
  rcases eq_or_ne k i with rfl|ki
  · rfl
  simpa only [one_mul] using left_scalar h ij ki kj 1 z u

theorem right_same (ij : i ≠ j) (ki : k ≠ i) (z u : K) :
    sample s F i k z u = sample s F i j z u := by
  rcases eq_or_ne k j with rfl|kj
  · rfl
  simpa only [map_one,mul_one,one_mul] using right_scalar h ij ki kj 1 z u

end QIso.Parabolic
