import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.Tactic.NoncommRing

/-! Extract one off-diagonal entry using three differences by
elementary shears. The entry ring may be noncommutative. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Coefficient
open Matrix
universe u v w
variable {K : Type u} [Field K] {E : Type v} [Ring E]
    {N : Type w} [Fintype N] [DecidableEq N]
    {U : AddSubgroup (Matrix N N E)} {ρ : K →+* E} {i j k l m : N} {x : E}

def diff {R : Type*} [Ring R] (A X : R) := A*X - X*A - A*X*A

theorem shear_diff {R : Type*} [Ring R] (A X : R) :
    (1+A)*X*(1-A) = X + diff A X := by unfold diff; noncomm_ring

theorem two {R : Type*} [Ring R] {A B : R} (ab : A*B = 0) (ba : B*A = 0) (X : R) :
    diff A (diff B X) = -(A*X*B + B*X*A) := by
  have left : A * diff B X = -(A*X*B) := by
    rw [diff,mul_sub,mul_sub,←mul_assoc,ab,zero_mul,←mul_assoc,←mul_assoc,←mul_assoc A B,ab,zero_mul,
      zero_mul,sub_zero,zero_sub]
  have right : diff B X * A = B*X*A := by
    rw [diff,sub_mul,sub_mul,mul_assoc X,ba,mul_zero,mul_assoc (B*X),ba,mul_zero,
      sub_zero,sub_zero]
  rw [diff,left,neg_mul,right,mul_assoc (A*X),ba,mul_zero,neg_zero,sub_zero]
  abel

theorem three {R : Type*} [Ring R] {A B C : R}
    (ab : A*B = 0) (ba : B*A = 0) (cb : C*B = 0) (bc : B*C = 0)
    (ac : A*C = 0) (X : R) : diff C (diff A (diff B X)) = -(C*A*X*B) := by
  have left : C * (A*X*B + B*X*A) = C*A*X*B := by
    simp only [mul_add,←mul_assoc,cb,zero_mul,add_zero]
  have right : (A*X*B + B*X*A)*C = 0 := by
    simp only [add_mul,mul_assoc,bc,ac,mul_zero,add_zero]
  rw [two ab ba,diff,mul_neg,neg_mul,right,left,neg_mul,mul_assoc (C*A*X),bc,
    mul_zero,neg_zero,sub_zero,sub_zero]

def Closed (ρ : K →+* E) (U : AddSubgroup (Matrix N N E)) :=
  ∀ (i j : N), i ≠ j → ∀ (a : K) (X : Matrix N N E),
    X ∈ U → diff (single i j (ρ a)) X ∈ U

variable (h : Closed ρ U)
include h
theorem extract_at (ij : i ≠ j) (ki : k ≠ i) (jl : j ≠ l) (mk : m ≠ k)
    (kj : k ≠ j) (lk : l ≠ k) (lm : l ≠ m) (im : i ≠ m)
    {Z : Matrix N N E} (z : Z ∈ U) : single m l (Z i j) ∈ U := by
  have w := h m k mk 1 _ (h k i ki 1 _ (h j l jl 1 Z z))
  rw [map_one,three (single_mul_single_of_ne _ _ _ _ ij _)
      (single_mul_single_of_ne _ _ _ _ lk _) (single_mul_single_of_ne _ _ _ _ kj _)
      (single_mul_single_of_ne _ _ _ _ lm _) (single_mul_single_of_ne _ _ _ _ im _),
    single_mul_single_same,single_mul_mul_single,one_mul,one_mul,mul_one,
    U.neg_mem_iff] at w
  exact w

end QIso.Coefficient
