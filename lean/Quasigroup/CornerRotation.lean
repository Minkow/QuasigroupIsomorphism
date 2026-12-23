import Quasigroup.CornerMotion

/-! A two-sided difference works for both a sign change and an
order-three rotation. It only uses the inverse of 4 or 3 on the module. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Corners
universe u v w
variable {I : Type v} [Fintype I] {R : Type u} [Ring R]
    {i j k : I} {x y a b : R} {m n : ℕ}

variable {B : Frame R I} {L : ℕ → AddSubgroup R}

variable {s : R}

def localUnit (B : Frame R I) (i : I) (t : R) :=
  Fix B t ∧ ∀ j, i ≠ j → Still B t j

namespace localUnit
variable (h : localUnit B i s)
include h

theorem left (e : a*B.f i = 0) : a*s = a := by
  have f (j : I) : a*B.f j*B.g j*s = a*B.f j*B.g j := by
    by_cases k : i = j
    · subst j; rw [e,zero_mul,zero_mul]
    rw [mul_assoc,(h.2 _ k).1]
  rw [B.from_cols a,add_mul,Finset.sum_mul,mul_assoc a B.o,h.1.1]
  simp only [f]

theorem right (e : B.g i*b = 0) : s*b = b := by
  have f (j : I) : s*(B.f j*(B.g j*b)) = B.f j*(B.g j*b) := by
    by_cases k : i = j
    · subst j; rw [e,mul_zero,mul_zero]
    rw [←mul_assoc,(h.2 _ k).2]
  rw [B.from_rows b,mul_add,Finset.mul_sum,←mul_assoc s B.o,h.1.2]
  simp only [f]

end localUnit

def lap (t u : R) := (1+1)-(t+u)
def diff (t u x : R) := x+x-(t*x*u+u*x*t)

structure Rotation (B : Frame R I) (i : I) (t u : R) (z : ℤ) : Prop where
  fwd : localUnit B i t
  rev : localUnit B i u
  column : (z : R)*lap t u*B.f i = B.f i
  row : B.g i*((z : R)*lap t u) = B.g i

variable {t u : R} {z : ℤ}
namespace Rotation
variable (h : Rotation B i t u z)
include h

theorem left (e : a*B.f i = 0) (x : R) : a * diff t u x = a*x*lap t u := by
  simp only [diff,lap,mul_sub,mul_add,←mul_assoc,h.fwd.left e,h.rev.left e,mul_one,add_comm]

theorem right (e : B.g i*b = 0) (x : R) : diff t u x * b = lap t u*(x*b) := by
  simp only [diff,lap,sub_mul,add_mul,mul_assoc,h.fwd.right e,h.rev.right e,one_mul]

theorem cut (x : R) : Cut B i x (z • diff t u x) where
  column a e := by
    rw [zsmul_eq_mul,←mul_assoc,← Int.cast_comm,mul_assoc (z:R) a,h.left e,
      ←mul_assoc (z:R),Int.cast_comm z (a*x),mul_assoc (a*x),mul_assoc (a*x),h.column]
  row b e := by
    rw [zsmul_eq_mul,mul_assoc,mul_assoc,h.right e,←mul_assoc (z:R),
      ←mul_assoc,h.row,mul_assoc]
  kill a b ha hb := by
    rw [zsmul_eq_mul,←mul_assoc,← Int.cast_comm,mul_assoc (z:R) a,h.left ha,
      mul_assoc,mul_assoc,lap,sub_mul,add_mul,add_mul,h.fwd.right hb,h.rev.right hb,
      one_mul,sub_self,mul_zero,mul_zero]

end Rotation

end QIso.Corners
