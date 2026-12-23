import Quasigroup.EntryRetraction
import Mathlib.LinearAlgebra.Matrix.Trace

/-! A projection to the scalar matrices commuting with the
matrix field. Averaging on entries restores exactly the cyclic
trace property required by elementary conjugations. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Coefficient
open Matrix
universe u v w
variable {K : Type u} [Field K] {E : Type v} [Ring E]
    {N : Type w} [Fintype N] [DecidableEq N]
    {U : AddSubgroup (Matrix N N E)} {ρ : K →+* E} {i j k l m : N} {x : E}

variable {p : ℕ} [Fact p.Prime]

variable [Fintype K] [Module (ZMod p) E]

def flat (N : Type*) [DecidableEq N] (y : E) := diagonal (fun _ : N => y)

omit [Fintype N] in
theorem flat_add (u v : E) : flat N (u+v) = flat N u + flat N v :=
  (diagonal_add _ _).symm

theorem sum_diagonal (u : E) :
    (∑ i : N, single i i u) = flat N u := by
  ext i j
  simp only [Matrix.sum_apply,single,of_apply,flat,diagonal_apply]
  by_cases h : i = j
  · subst j
    simp
  simp [ite_and,h]

theorem diff_eq (i j : N) (a : E) (X : Matrix N N E) :
    diff (single i j a) X i j = a*X j j - X i i*a - a*X j i*a := by
  rw [diff,sub_apply,sub_apply,single_mul_apply_same,mul_single_apply_same,
    single_mul_mul_single,single_apply_same]

theorem flat_fixed (ij : i ≠ j) (a y : E) (c : a*y=y*a) :
    diff (single i j a) (flat N y) = 0 := by
  have l : single i j a * flat N y = single i j (a*y) := by
    ext u v
    rw [flat,mul_diagonal]
    simp [single,ite_mul]
  have r : flat N y * single i j a = single i j (y*a) := by
    ext u v
    rw [flat,diagonal_mul]
    simp [single,mul_ite]
  rw [diff,l,r,single_mul_single_of_ne _ _ _ _ ij.symm,sub_zero,c,sub_self]

variable (ρ p)
def centralTrace : Matrix N N E →+ Matrix N N E :=
  AddMonoidHom.mk' (fun X => (Fintype.card N : ZMod p)⁻¹ • flat N (average ρ p X.trace))
    (fun X Y => by dsimp only; rw [trace_add,map_add,flat_add,smul_add])

theorem central_eval (X : Matrix N N E) :
    centralTrace ρ p X = flat N ((Fintype.card N : ZMod p)⁻¹ • average ρ p X.trace) := by
  change (Fintype.card N : ZMod p)⁻¹ • flat N (average ρ p X.trace) = _
  unfold flat
  rw [←diagonal_smul]
  rfl

theorem central_fixed (ij : i ≠ j) (a : K) (X : Matrix N N E) :
    diff (single i j (ρ a)) (centralTrace ρ p X) = 0 := by
  rw [central_eval]
  apply flat_fixed ij
  let l : E →+ E := AddMonoidHom.mulLeft (ρ a)
  let r : E →+ E := AddMonoidHom.mulRight (ρ a)
  change l (_ • _) = r (_ • _)
  rw [ZMod.map_smul,ZMod.map_smul]
  exact congrArg (_ • ·) (show l (average ρ p X.trace) = r (average ρ p X.trace) from
    commutes ρ p _ _)

theorem central_diff (ij : i ≠ j) (a : K) (X : Matrix N N E) :
    centralTrace ρ p (diff (single i j (ρ a)) X) = 0 := by
  rw [central_eval,diff,trace_sub,trace_sub,trace_single_mul,trace_mul_single,
    single_mul_mul_single,trace_single_eq_of_ne _ _ _ ij,sub_zero,map_sub]
  change flat N (_ • (average ρ p (ρ a * X j i) - average ρ p (X j i * ρ a))) = _
  rw [cyclic,sub_self,smul_zero]
  exact diagonal_zero

end QIso.Coefficient
