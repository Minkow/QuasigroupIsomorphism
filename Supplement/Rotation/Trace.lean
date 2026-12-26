import Mathlib.LinearAlgebra.Matrix.Charpoly.FiniteField
import Supplement.LinearPair.Generators

/-!
# A local two-dimensional rotation with prescribed trace

For a nonzero trace a with a² ≠ 4, the q-th power is either
the original rotation or its inverse. Trace and determinant in
the two-dimensional commuting algebra suffice, also in characteristic two.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Rotation
open _root_.Matrix BlockTest Subgroup
open BlockTest.Standard
attribute [local instance] naturalAction
universe v
variable {K : Type v} [Field K] {N : Type} [Fintype N] [DecidableEq N]
  {i j k : N}

def plane (a : K) : Matrix (Fin 2) (Fin 2) K := !![0, -1; 1, a]

theorem coefficients {a v w : K} (u : a ≠ 0) (s : a^2 ≠ 4) (h : 2*v+a*w = a)
    (d : v*(v+a*w)+w^2 = 1) : (v = 0 ∧ w = 1) ∨ (v = a ∧ w = -1) := by
  have e : (a^2-4)*(w^2-1) = 0 := by
    linear_combination (2*v+a*w+a)*h - 4*d
  have b := (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr s)
  have k : v*(v-a) = 0 := by linear_combination v*h - d + b
  rcases mul_eq_zero.mp k with z|z
  · left
    refine ⟨z,mul_left_cancel₀ u ?_⟩
    rw [z, mul_zero,zero_add] at h
    rw [mul_one,h]
  right
  have c := sub_eq_zero.mp z
  refine ⟨c,mul_left_cancel₀ u ?_⟩
  rw [c] at h
  linear_combination h

theorem powers [Fintype K] (a : K) (u : a ≠ 0) (s : a^2 ≠ 4) :
    let M := plane a ^ Fintype.card K
    (M 0 0 = 0 ∧ M 0 1 = -1 ∧ M 1 0 = 1 ∧ M 1 1 = a) ∨
    (M 0 0 = a ∧ M 0 1 = 1 ∧ M 1 0 = -1 ∧ M 1 1 = 0) := by
  intro M
  have c : plane a * M = M * plane a := (Commute.refl _).pow_right _
  have b := congrArg (fun X => X 0 0) c
  have g := congrArg (fun X => X 0 1) c
  simp [plane,Matrix.mul_apply,Fin.sum_univ_two] at b g
  have x : M 0 1 = -M 1 0 := by linear_combination -b
  have y : M 1 1 = M 0 0 + a*M 1 0 := by rw [x] at g; linear_combination -g
  have tr : M.trace = a := by
    unfold M
    rw [FiniteField.trace_pow_card,FiniteField.pow_card,Matrix.trace_fin_two]
    simp [plane]
  have dt : M.det = 1 := by
    unfold M
    rw [Matrix.det_pow,Matrix.det_fin_two]
    simp [plane]
  rw [Matrix.trace_fin_two,y] at tr
  rw [Matrix.det_fin_two,y,x] at dt
  rcases coefficients u s (v := M 0 0) (w := M 1 0) (by linear_combination tr)
      (by linear_combination dt) with ⟨h,l⟩|⟨h,l⟩
  · exact Or.inl ⟨h,by rw [x,l],l,by rw [y,h,l,mul_one,zero_add]⟩
  exact Or.inr ⟨h,by rw [x,l,neg_neg],l,by rw [y,h,l,mul_neg_one,add_neg_cancel]⟩

end QIso.Supplement.Rotation
