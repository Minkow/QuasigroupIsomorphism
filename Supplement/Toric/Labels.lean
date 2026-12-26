import Supplement.Abelian.Pairs

/-!
# Reading one or two bits from an additive projection

Over the binary field two distinct nonzero operator values are
linearly independent. This distinction will be made after reading.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Toric
open Commuting
universe u v w
variable {V : Type u} [AddCommGroup V] {G : Type v} [Group G] {I : Type w} [Fintype I]

def bit (s : V) (b : Bool) := if b then s else 0

theorem map_bit (P : V →+ V) (s : V) (a : Bool) : P (bit s a) = bit (P s) a := by
  unfold bit
  split <;> simp

theorem zero_bit (b : Bool) : bit (0 : V) b = 0 := by simp [bit]

theorem bit_mem {A : AddSubgroup V} {s : V} (m : s ∈ A) (b : Bool) : bit s b ∈ A := by
  unfold bit
  split
  · exact m
  exact A.zero_mem

theorem bit_inj {s : V} (e : s ≠ 0) : Function.Injective (bit s) := by
  intro a b h
  have d (r : Bool) : bit s r ≠ 0 ↔ r = true := by simp [bit,e]
  rw [Bool.eq_iff_iff,←d,←d,h]

def two (s t : V) (b : Bool × Bool) := bit s b.1 + bit t b.2

theorem two_mem {A : AddSubgroup V} {s t : V} (m : s ∈ A) (n : t ∈ A) (b : Bool × Bool) :
    two s t b ∈ A := A.add_mem (bit_mem m _) (bit_mem n _)

theorem two_zero {P : V →+ V} {s t : V} (a : P s = 0) (b : P t = 0) (c : Bool × Bool) :
    P (two s t c) = 0 := by rw [two,map_add,map_bit,map_bit,a,b,zero_bit,zero_bit,zero_add]

section
variable {B : Type u} [Ring B] [CharP B 2]

omit [CharP B 2] in
theorem cancel_bit {s : B} {a b : Bool} (n : a ≠ b) : bit s a + bit s b = s := by
  rw [Bool.eq_not_of_ne n]
  by_cases h : b = true
  · simp [bit,h]
  simp [bit,Bool.eq_false_iff.mpr h]

theorem two_inj {P : B →+ B} {s t : B} (a : P s ≠ 0) (b : P t ≠ 0) (e : P s ≠ P t) :
    Function.Injective (fun c => P (two s t c)) := by
  intro u v h
  simp only [two,map_add,map_bit] at h
  have f := (CharTwo.add_eq_zero.mpr h)
  rw [add_add_add_comm] at f
  by_cases r : u.1 = v.1
  · rw [r] at h
    exact Prod.ext r (bit_inj b (add_left_cancel h))
  by_cases k : u.2 = v.2
  · rw [k] at h
    exact (r (bit_inj a (add_right_cancel h))).elim
  rw [cancel_bit r,cancel_bit k] at f
  exact (e (CharTwo.add_eq_zero.mp f)).elim

end

variable {B : Type u} [Ring B] {R : G →* B} {s : B} {x y : G}

theorem cut_left (e : cut R x s = 0) (t : B) : cut R x (s*t) = s * cut R x t := by
  change s-R x*(s*R x⁻¹) = 0 at e
  have c : R x*s = s*R x := by
    have a := congrArg (· * R x) (sub_eq_zero.mp e)
    simp only [mul_assoc,←map_mul R x⁻¹,inv_mul_cancel,map_one,mul_one] at a
    exact a.symm
  change s*t - R x*(s*t*R x⁻¹) = s*(t-R x*(t*R x⁻¹))
  rw [mul_sub,mul_assoc s t,←mul_assoc (R x) s,c,mul_assoc]

theorem cut_right (e : cut R x s = 0) (t : B) : cut R x (t*s) = cut R x t * s := by
  change s-R x*(s*R x⁻¹) = 0 at e
  have c : s * R x⁻¹ = R x⁻¹*s := by
    have a := congrArg (R x⁻¹ * ·) (sub_eq_zero.mp e)
    dsimp only at a
    rw [←mul_assoc (R x⁻¹) (R x),←map_mul,inv_mul_cancel,map_one,one_mul] at a
    exact a.symm
  change t*s - R x*(t*s*R x⁻¹) = (t-R x*(t*R x⁻¹))*s
  rw [sub_mul,mul_assoc t,c,mul_assoc,mul_assoc]

theorem cut_fixed (R : G →* B) (e : Commute x y) : cut R x (R y) = 0 := by
  rw [cut_apply,show MulAut.conj x y = y from mul_inv_eq_of_eq_mul e.eq,sub_self]

end QIso.Supplement.Toric
