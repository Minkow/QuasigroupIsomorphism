import Quasigroup.CrossSparse

/-! A first commutator reads a row of the inverse difference.
The second reads any selected entry of that row. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Cross
open Subgroup Separation
universe u v w
variable {G : Type u} [Group G] {A B H R : Subgroup G}

local notation "End" => AddMonoid.End
variable {M : Type v} [AddCommGroup M] {x y : G} {U : AddSubgroup M}

variable {p l a b : ℕ}

open Matrix BlockTest
variable {N : Type w} [Fintype N] [DecidableEq N] {K : Type*} [Field K]
    {i j k t : N}

local notation "SL" => SpecialLinearGroup N K
variable {o v r : N} {S T : Set N} {g h : SpecialLinearGroup N K}

theorem Inside.read_row (d : Inside S g) (m : o ∉ S) (e : o ≠ i) :
    off ⁅g,move K e 1⁆ = single o i 1 * off g⁻¹ := by
  let E : Matrix N N K := single o i 1
  have p : g.val * E = E := by
    rw [off_add,Matrix.add_mul,Matrix.one_mul,d.zero_right m,add_zero]
  have t : E*off g⁻¹*E = 0 := by
    rw [Matrix.mul_assoc,d.inv.zero_right m,Matrix.mul_zero]
  have eq : (g*move K e 1*g⁻¹).val = (1+E*off g⁻¹)*(move K e 1).val := by
    rw [SpecialLinearGroup.coe_mul,SpecialLinearGroup.coe_mul,
      show (move K e 1).val = 1+E from rfl,Matrix.mul_add,Matrix.mul_one,p,
      Matrix.add_mul,←SpecialLinearGroup.coe_mul,mul_inv_cancel,
      SpecialLinearGroup.coe_one,Matrix.mul_add,Matrix.mul_one,Matrix.add_mul,
      Matrix.one_mul,t,add_zero]
    rw [off,Matrix.mul_sub,Matrix.mul_one]
    abel
  rw [off,commutatorElement_def,SpecialLinearGroup.coe_mul,eq,Matrix.mul_assoc,
    ←SpecialLinearGroup.coe_mul,mul_inv_cancel,SpecialLinearGroup.coe_one,
    Matrix.mul_one,add_sub_cancel_left]

theorem Inside.row_disjoint (d : Inside S g) (m : o ∉ S)
    (e : o ≠ i) (f : o ≠ j) (h : SpecialLinearGroup N K) (a : Inside T h) (om : o ∉ T) :
    off ⁅g,move K e 1⁆ * off ⁅h,move K f 1⁆ = 0 := by
  rw [d.read_row m e]
  have q : off g⁻¹ * off ⁅h,move K f 1⁆ = 0 := by
    rw [a.read_row (S := T) (o := o) om f,←Matrix.mul_assoc,d.inv.zero_right m,
      Matrix.zero_mul]
  rw [Matrix.mul_assoc,q,Matrix.mul_zero]

theorem brackets (a b c : SpecialLinearGroup N K)
    (d : off a * off b = off c) (e : off b * off a = 0)
    (f : off c * off b = 0) (t : off c * off a = 0) : ⁅a,b⁆ = c := by
  rw [commutatorElement_def,mul_inv_eq_iff_eq_mul,mul_inv_eq_iff_eq_mul]
  apply Subtype.ext
  simp only [SpecialLinearGroup.coe_mul]
  rw [off_add a,off_add b,off_add c]
  simp only [Matrix.add_mul,Matrix.mul_add,Matrix.one_mul,Matrix.mul_one,d,e,f,t,
    Matrix.zero_mul]
  abel

theorem read_single (e : o ≠ i) (f : j ≠ v) (q : o ≠ v)
    (d : Inside S g) (m : o ∉ S) (n : off g⁻¹ i j ≠ 0) :
    ⁅⁅g,move K e 1⁆,move K f (off g⁻¹ i j)⁻¹⁆ = move K q 1 := by
  apply brackets
  · rw [d.read_row m e,off_move,off_move,single_mul_mul_single,one_mul,
      mul_inv_cancel₀ n]
  · rw [off_move,d.read_row m e,←Matrix.mul_assoc,
      single_mul_single_of_ne _ _ _ _ q.symm,Matrix.zero_mul]
  · rw [off_move,off_move,single_mul_single_of_ne _ _ _ _ f.symm]
  rw [off_move,d.read_row m e,←Matrix.mul_assoc,
    single_mul_single_of_ne _ _ _ _ q.symm,Matrix.zero_mul]

end QIso.Cross
