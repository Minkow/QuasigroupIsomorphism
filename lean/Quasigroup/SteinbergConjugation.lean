import Quasigroup.SteinbergGrid

/-! Conjugation by one root on a disjoint row or column block. Only the composable case contributes a new factor. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Steinberg
open Matrix (SpecialLinearGroup)
open Subgroup BlockTest Separation Separation.Extension
universe u v w
variable {K : Type u} [Field K] {N : Type} [Fintype N] [DecidableEq N]
  {G : Type u} [Group G] {i j k l m : N} {a b c : K} {x y z : G}
set_option maxHeartbeats 440000

variable (E : Cover N K G)
open BlockTest.Standard
attribute [local instance] naturalAction
variable {s t r : Kˣ} {σ : Equiv.Perm N} {f : N → Kˣ}
variable {S T S' T' : Finset N} {d : N}
namespace Cover

theorem conj_left (ij : i ≠ j) (ik : i ≠ k) (kj : k ≠ j) (a b : K) :
    MulAut.conj (E.root ik a) (E.root kj b) = E.root ij (a*b) * E.root kj b := by
  rw [←E.chain ij ik kj,commutatorElement_def,MulAut.conj_apply,inv_mul_cancel_right]

theorem conj_right (ij : i ≠ j) (ik : i ≠ k) (kj : k ≠ j) (a b : K) :
    MulAut.conj (E.root kj b) (E.root ik a) = E.root ij (-(a*b)) * E.root ik a := by
  rw [E.neg,←E.chain ij ik kj,commutatorElement_inv,commutatorElement_def,
    MulAut.conj_apply,inv_mul_cancel_right]

theorem conj_quiet (ij : i ≠ j) (kl : k ≠ l) (il : i ≠ l) (jk : j ≠ k) (a b : K) :
    MulAut.conj (E.root ij a) (E.root kl b) = E.root kl b := by
  rw [MulAut.conj_apply,(E.separate ij kl il jk a b).eq,mul_inv_cancel_right]

theorem push_col (hk : k ∈ S) (ki : k ≠ i) (kl : k ≠ l) (a : K) (hx : x ∈ E.col S i) :
    MulAut.conj (E.root kl a) x ∈ E.col S i := by
  refine E.col_induction (p := fun u => MulAut.conj (E.root kl a) u ∈ E.col S i)
    (by simp) ?_ hx
  intro j hj ji b y _ ih
  rw [map_mul]
  apply (E.col _ _).mul_mem _ ih
  by_cases h : l = j
  · subst l
    rw [E.conj_left ki kl ji]
    exact (E.col _ _).mul_mem (E.col_root hk ki _) (E.col_root hj ji b)
  rw [E.conj_quiet kl ji ki h]
  exact E.col_root hj ji b

theorem push_row (hl : l ∈ S) (li : l ≠ i) (kl : k ≠ l) (a : K) (hx : x ∈ E.row S i) :
    MulAut.conj (E.root kl a) x ∈ E.row S i := by
  refine E.row_induction (p := fun u => MulAut.conj (E.root kl a) u ∈ E.row S i)
    (by simp) ?_ hx
  intro j hj ij b y _ ih
  rw [map_mul]
  apply (E.row _ _).mul_mem _ ih
  by_cases h : k = j
  · subst k
    rw [E.conj_right li.symm ij kl]
    exact (E.row _ _).mul_mem (E.row_root hl li.symm _) (E.row_root hj ij b)
  rw [E.conj_quiet kl ij h li]
  exact E.row_root hj ij b

end Cover

end QIso.Steinberg

