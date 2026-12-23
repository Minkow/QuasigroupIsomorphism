import Quasigroup.CrossReading
import Quasigroup.SLGenerate

/-! Every elementary transvection admits one commutator pair per
remaining coordinate, with coefficient one on the second leg. -/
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

theorem commute_moves (e : i ≠ j) (f : k ≠ t) (q : j ≠ k) (s : t ≠ i) (x y : K) :
    Commute (move K e x) (move K f y) := by
  apply Subtype.ext
  simp only [SpecialLinearGroup.coe_mul,move,transvection,Matrix.add_mul,Matrix.mul_add,
    Matrix.one_mul,Matrix.mul_one,single_mul_single_of_ne _ _ _ _ q,
    single_mul_single_of_ne _ _ _ _ s,add_zero]
  abel

theorem repeat_move (e : i ≠ j) (x : K) (n : ℕ) :
    move K e x ^ n = move K e (n • x) := by
  induction n with
  | zero =>
    rw [pow_zero,zero_smul]
    exact Subtype.ext (show (1 : Matrix N N K) = transvection i j 0 by simp)
  | succ n ih =>
    rw [pow_succ,ih,add_smul,one_smul]
    exact Subtype.ext (transvection_mul_transvection_same i j e (n • x) x)

theorem period [CharP K p] (e : i ≠ j) (x : K) : move K e x ^ p = 1 := by
  rw [repeat_move,nsmul_eq_mul,CharP.cast_eq_zero K p,zero_mul]
  exact Subtype.ext (show transvection i j (0:K) = 1 by simp)

def rest (i j : N) := (Finset.univ.erase i).erase j

theorem outside {i j : N} (l : ↥(rest i j)) : i ≠ l.val ∧ l.val ≠ j :=
  ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp l.property).2).1.symm,
    (Finset.mem_erase.mp l.property).1⟩

theorem count_rest (e : i ≠ j) : Fintype.card ↥(rest i j) = Fintype.card N - 2 := by
  rw [Fintype.card_coe,rest,Finset.card_erase_of_mem (by simp [e.symm]),
    Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ]
  omega

def witnesses (e : i ≠ j) (x : K) : Pairs (move K e x) ↥(rest i j) where
  left l := move K (outside l).1 x
  right l := move K (outside l).2 1
  lt l := commute_moves _ _ (outside l).1.symm e.symm x _
  rt l := commute_moves _ _ e.symm (outside l).2.symm _ x
  pair l := by rw [across e (outside l).1 (outside l).2,mul_one]
  apart _ _ h := commute_moves _ _ (fun k => h (Subtype.ext k)) e.symm _ _

end QIso.Cross
