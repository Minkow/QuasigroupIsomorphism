import Quasigroup.SamplerGrowth
import Mathlib.Data.List.MinMax
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! A deterministic choice of probes, with repetitions. Count every occurrence. -/
set_option autoImplicit false
namespace QIso.Sampler
open Finset
universe u v w t
variable {X : Type u} [DecidableEq X]

def hits (S : Finset X) (P : List X) :=
  P.countP (fun x => decide (x ∈ S))

theorem hit (S : Finset X) (x : X) (P : List X) :
    hits S (x::P) = hits S P + if x ∈ S then 1 else 0 := by
  simp only [hits,List.countP_cons,decide_eq_true_eq]

def potential (F : Finset (Finset X)) (P : List X) : ℕ :=
  ∑ S ∈ F, 2^hits S P

theorem empty (F : Finset (Finset X)) : potential F [] = F.card := by
  simp [potential,hits]

theorem one_more (P : List X) (S : Finset X) (x : X) :
    2^hits S (x::P) = ((1:ℕ) + if x ∈ S then 1 else 0)*2^hits S P := by
  rw [hit]
  split
  · rw [pow_succ']
  · simp

variable [Fintype X]

theorem average (S : Finset X) (P : List X) :
    (∑ x : X, (2:ℕ)^hits S (x::P)) = (Fintype.card X + S.card)*2^hits S P := by
  simp_rw [one_more]
  rw [← sum_mul,sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_one,
    sum_boole,filter_mem_eq_inter,univ_inter,Nat.cast_id]

def Thin (b : ℕ) (F : Finset (Finset X)) : Prop :=
  ∀ S ∈ F, 4*b*S.card ≤ Fintype.card X

variable {b : ℕ} {F : Finset (Finset X)}

theorem sum_growth (h : Thin b F) (P : List X) :
    4*b * (∑ x : X, potential F (x::P)) ≤
      Fintype.card X * ((4*b+1)*potential F P) := by
  unfold potential
  rw [sum_comm,mul_sum,mul_sum,mul_sum]
  apply sum_le_sum
  intro S hS
  rw [average,← mul_assoc,← mul_assoc]
  apply Nat.mul_le_mul_right
  rw [mul_add,mul_add,mul_one,mul_comm (4*b)]
  exact Nat.add_le_add_left (h S hS) _

end QIso.Sampler

