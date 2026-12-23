import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Subgroup.Basic

/-! Write a decomposition inside a single associative ring. The i-th
inclusion and projection use the same reference copy for each i. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Corners
universe u v w
variable {I : Type v} [Fintype I] {R : Type u} [Ring R]
    {i j k : I} {x y a b : R} {m n : ℕ}

structure Frame (R : Type u) [Ring R] (I : Type v) [Fintype I] where
  o : R
  f : I → R
  g : I → R
  og : ∀ i, g i * o = 0
  of' : ∀ i, o * f i = 0
  disjoint : ∀ i j, i ≠ j → g i * f j = 0
  complete : o + ∑ i, f i * g i = 1
  fresh : ∀ i j : I, ∃ k, i ≠ k ∧ j ≠ k

namespace Frame
variable (B : Frame R I)

def entry (x : R) (i j : I) := B.g i * x * B.f j

theorem split (a b : R) :
    a * b = a * B.o * b + ∑ i, a * B.f i * (B.g i * b) := by
  have h := congrArg (fun r => a*r*b) B.complete
  simpa only [mul_one,add_mul,mul_add,Finset.mul_sum,Finset.sum_mul,mul_assoc] using h.symm

theorem from_rows (a : R) :
    a = B.o * a + ∑ i, B.f i * (B.g i * a) := by
  simpa using B.split 1 a

theorem from_cols (a : R) :
    a = a * B.o + ∑ i, a * B.f i * B.g i := by
  simpa using B.split a 1

theorem no_row (a : R) (h : B.o * a = 0) (u : ∀ i, B.g i * a = 0) : a = 0 := by
  exact (B.from_rows a).trans (by simp [h,u])

theorem no_col (a : R) (h : a * B.o = 0) (u : ∀ i, a * B.f i = 0) : a = 0 := by
  exact (B.from_cols a).trans (by simp [h,u])

theorem one_row (a : R) (j : I) (h : B.o * a = 0)
    (u : ∀ i, i ≠ j → B.g i * a = 0) : a = B.f j * (B.g j * a) := by
  refine (B.from_rows a).trans ?_
  rw [h,zero_add,Finset.sum_eq_single j]
  · intro i _ d
    rw [u i d,mul_zero]
  simp

theorem one_col (a : R) (j : I) (h : a * B.o = 0)
    (u : ∀ i, j ≠ i → a * B.f i = 0) : a = a * B.f j * B.g j := by
  refine (B.from_cols a).trans ?_
  rw [h,zero_add,Finset.sum_eq_single j]
  · intro i _ d
    rw [u i (Ne.symm d),zero_mul]
  simp

theorem product (x y : R) (i j : I) :
    B.entry (x*y) i j =
      B.g i*x*B.o*(y*B.f j) + ∑ k, B.entry x i k * B.entry y k j := by
  simpa only [entry,mul_assoc] using B.split (B.g i*x) (y*B.f j)

theorem sub (x y : R) (i j : I) :
    B.entry (x-y) i j = B.entry x i j - B.entry y i j := by simp [entry,mul_sub,sub_mul]

end Frame

end QIso.Corners
