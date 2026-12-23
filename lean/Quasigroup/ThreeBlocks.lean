import Quasigroup.RectangleSeparation

/-! Multiplication on actual matrices with three diagonal blocks.
The two-block case is obtained by making an end block empty. -/
noncomputable section
set_option autoImplicit false
namespace QIso.BlockTest
open Matrix
universe u v w t r
variable {K : Type u} [CommRing K] {I : Type v} {J : Type w} {L : Type t}
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L]

namespace Tri
abbrev Big (K I J L : Type*) := Matrix (I ⊕ J ⊕ L) (I ⊕ J ⊕ L) K
variable {A A' : Matrix I I K} {B B' : Matrix J J K} {C C' : Matrix L L K}
  {X X' : Matrix I J K} {Y Y' : Matrix J L K} {Z Z' : Matrix I L K}

def mat (A : Matrix I I K) (B : Matrix J J K) (C : Matrix L L K)
    (X : Matrix I J K) (Y : Matrix J L K) (Z : Matrix I L K) : Big K I J L :=
  Matrix.of fun
    | .inl i, .inl j => A i j
    | .inl i, .inr (.inl j) => X i j
    | .inl i, .inr (.inr j) => Z i j
    | .inr (.inl i), .inr (.inl j) => B i j
    | .inr (.inl i), .inr (.inr j) => Y i j
    | .inr (.inr i), .inr (.inr j) => C i j
    | _, _ => 0

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L] in
theorem mat_eq :
    mat A B C X Y Z = mat A' B' C' X' Y' Z' ↔
    A = A' ∧ B = B' ∧ C = C' ∧ X = X' ∧ Y = Y' ∧ Z = Z' := by
  constructor
  · intro e
    exact ⟨Matrix.ext fun i j => congrArg (fun t => t (.inl i) (.inl j)) e,
      Matrix.ext fun i j => congrArg (fun t => t (.inr (.inl i)) (.inr (.inl j))) e,
      Matrix.ext fun i j => congrArg (fun t => t (.inr (.inr i)) (.inr (.inr j))) e,
      Matrix.ext fun i j => congrArg (fun t => t (.inl i) (.inr (.inl j))) e,
      Matrix.ext fun i j => congrArg (fun t => t (.inr (.inl i)) (.inr (.inr j))) e,
      Matrix.ext fun i j => congrArg (fun t => t (.inl i) (.inr (.inr j))) e⟩
  rintro ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  rfl

omit [Fintype I] [Fintype J] [Fintype L] in
theorem mat_one : (mat 1 1 1 0 0 0 : Big K I J L) = 1 := by
  ext (i|i|i) (j|j|j) <;> simp [mat,Matrix.one_apply]

omit [DecidableEq I] [DecidableEq J] [DecidableEq L] in
theorem mat_mul :
    mat A B C X Y Z * mat A' B' C' X' Y' Z' =
      mat (A*A') (B*B') (C*C') (A*X'+X*B') (B*Y'+Y*C') (A*Z'+(X*Y'+Z*C')) := by
  ext (i|i|i) (j|j|j) <;> simp [Matrix.mul_apply,Fintype.sum_sum_type,mat]

def unip (X : Matrix I J K) (Y : Matrix J L K) (Z : Matrix I L K) := mat 1 1 1 X Y Z
def diag (A : Matrix I I K) (B : Matrix J J K) (C : Matrix L L K) := mat A B C 0 0 0

theorem unip_mul :
    unip X Y Z * unip X' Y' Z' = unip (X'+X) (Y'+Y) (Z'+(X*Y'+Z)) := by
  simp [unip,mat_mul]

omit [DecidableEq I] [DecidableEq J] [DecidableEq L] in
theorem diag_mul : diag A B C * diag A' B' C' = diag (A*A') (B*B') (C*C') := by
  simp [diag,mat_mul]

theorem against :
    diag A B C * unip X Y Z = unip X' Y' Z' * diag A B C ↔
      A*X = X'*B ∧ B*Y = Y'*C ∧ A*Z = Z'*C := by
  simp [unip,diag,mat_mul,mat_eq]

end Tri
end QIso.BlockTest
