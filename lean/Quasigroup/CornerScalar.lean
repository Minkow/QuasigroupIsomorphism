import Quasigroup.CornerRotation
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.NoncommRing

/-! The integers 4 and 3 enter only as units on a finite abelian
p-group. The identity works without any division operation on the ring. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Corners
universe u v w
variable {I : Type v} [Fintype I] {R : Type u} [Ring R]
    {i j k : I} {x y a b : R} {m n : ℕ}

variable {B : Frame R I} {L : ℕ → AddSubgroup R}

variable {t u : R} {q e : ℕ}

theorem inverted (dead : (e : R) = 0) (co : q.Coprime e) :
    (Nat.gcdA q e : R) * (q : R) = 1 := by
  have z := Nat.gcd_eq_gcd_ab q e
  rw [co.gcd_eq_one,Nat.cast_one] at z
  have k := congrArg (fun i : ℤ => (i:R)) z
  simp only [Int.cast_one,Int.cast_add,Int.cast_mul,Int.cast_natCast,dead,zero_mul,add_zero] at k
  rw [Int.cast_comm]
  exact k.symm

theorem scaled (d : localUnit B i t) (r : localUnit B i u)
    (dead : (e : R) = 0) (co : q.Coprime e)
    (col : lap t u * B.f i = (q : R)*B.f i)
    (row : B.g i * lap t u = (q : R)*B.g i) :
    Rotation B i t u (Nat.gcdA q e) where
  fwd := d
  rev := r
  column := by rw [mul_assoc,col,←mul_assoc,inverted dead co,one_mul]
  row := by rw [←mul_assoc,←Int.cast_comm,mul_assoc,row,←mul_assoc,inverted dead co,one_mul]

theorem sign (d : localUnit B i t) (dead : (e : R) = 0) (co : Nat.Coprime 4 e)
    (col : t * B.f i = -B.f i) (row : B.g i * t = -B.g i) :
    Rotation B i t t (Nat.gcdA 4 e) := by
  apply scaled d d dead co
  · rw [lap,sub_mul,add_mul,add_mul,col,Nat.cast_ofNat]; noncomm_ring
  rw [lap,mul_sub,mul_add,mul_add,row,Nat.cast_ofNat]; noncomm_ring

theorem third (d : localUnit B i t) (r : localUnit B i u)
    (dead : (e : R) = 0) (co : Nat.Coprime 3 e)
    (col : (t+u) * B.f i = -B.f i) (row : B.g i * (t+u) = -B.g i) :
    Rotation B i t u (Nat.gcdA 3 e) := by
  apply scaled d r dead co
  · rw [lap,sub_mul,col,Nat.cast_ofNat]; noncomm_ring
  rw [lap,mul_sub,row,Nat.cast_ofNat]; noncomm_ring

end QIso.Corners
