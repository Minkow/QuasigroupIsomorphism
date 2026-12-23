import Quasigroup.SeparatePowers
import Quasigroup.BlockCycle

/-! Rectangular blocks fixed by the test element. The upper
rectangle and the center of an upper triangular radical are
handled without a commutator description of the center. -/
noncomputable section
set_option autoImplicit false
namespace QIso.BlockTest
open Matrix
universe u v w t r
variable {K : Type u} [CommRing K] {I : Type v} {J : Type w} {L : Type t}
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L]
  {A : Matrix I I K} {B : Matrix J J K} {X : Matrix I J K}

def onLeft (X : Matrix I J K) : Matrix I I K →+ Matrix I J K :=
  AddMonoidHom.mk' (fun A => A * X) fun _ _ => Matrix.add_mul _ _ _

def onRight (X : Matrix I J K) : Matrix J J K →+ Matrix I J K :=
  AddMonoidHom.mk' (fun B => X * B) fun _ _ => Matrix.mul_add _ _ _

theorem same_on (h : A*X = X*B) (n : ℕ) : onLeft X (A^n) = onRight X (B^n) := by
  change A^n * X = X * B^n
  induction n with
  | zero => rw [pow_zero,pow_zero,Matrix.one_mul,Matrix.mul_one]
  | succ n ih => rw [pow_succ,pow_succ,Matrix.mul_assoc,h,← Matrix.mul_assoc,ih,Matrix.mul_assoc]

namespace Shape
variable (a : Shape)

theorem rectangle (ha : a.forward A = 0) (hb : a.backward B = 0) (h : A*X = X*B) : X = 0 := by
  have k : ∀ U W, onLeft X W = 0 → onLeft X (U*W) = 0 := by
    intro U W e
    change W*X = 0 at e
    change U*W*X = 0
    rw [Matrix.mul_assoc,e,Matrix.mul_zero]
  have e := a.exclude (onLeft X) (onRight X) (same_on h) ha hb k
  change (1 : Matrix I I K)*X = 0 at e
  rwa [Matrix.one_mul] at e

omit [Fintype J] [DecidableEq J] in
theorem row (ha : a.forward A = 0) (h : A*X = X) : X = 0 := by
  have e := a.fixed_forward (onLeft X) ha (by
    intro n
    change A^n * X = (1 : Matrix I I K)*X
    induction n with
    | zero => rw [pow_zero]
    | succ n ih => rw [pow_succ,Matrix.mul_assoc,h,ih])
  change (1 : Matrix I I K)*X = 0 at e
  rwa [Matrix.one_mul] at e

omit [Fintype I] [DecidableEq I] in
theorem column (hb : a.backward B = 0) (h : X*B = X) : X = 0 := by
  have e := a.fixed_backward (onRight X) hb (by
    intro n
    change X * B^n = X*(1 : Matrix J J K)
    induction n with
    | zero => rw [pow_zero]
    | succ n ih => rw [pow_succ',← Matrix.mul_assoc,h,ih])
  change X*(1 : Matrix J J K) = 0 at e
  rwa [Matrix.mul_one] at e

theorem backward_transpose (hb : a.backward B = 0) : a.backward Bᵀ = 0 := by
  have e := congrArg Matrix.transpose hb
  cases a <;> simpa only [backward,transpose_pow,transpose_one,transpose_sub,transpose_add,
    transpose_zero] using e

theorem no_center (ha : a.forward A = 0) (hb : a.forward B = 0)
    {C : Matrix J J K} (inv : C*B = 1) (h : A*X*Bᵀ = X) : X = 0 := by
  have c : a.backward C = 0 := by rw [a.reciprocal _ inv,hb,mul_zero]
  apply a.rectangle ha (a.backward_transpose c)
  conv_rhs => rw [← h]
  rw [Matrix.mul_assoc,← Matrix.transpose_mul,inv,Matrix.transpose_one,Matrix.mul_one]

end Shape
end QIso.BlockTest
