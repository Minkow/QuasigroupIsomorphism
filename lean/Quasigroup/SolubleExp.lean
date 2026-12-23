import Quasigroup.AutRough

/-! The elementary exponential bound needs no classification input.
A separate argument for primitive groups breaks the dependency on linear order. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Soluble
open Equiv MulAction Subgroup Factors Overlap
universe u v
variable {X : Type u} {J : Subgroup (Perm X)} {E : Type u} [Group E]

theorem rough_exp (n : ℕ) (pos : 0 < n) :
    n ^ (Nat.log 2 n + 1) ≤ 2^(4*(n-1)) := by
  by_cases h : n = 1
  · subst n; simp
  have le := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  refine (Nat.pow_le_pow_left le.le _).trans ?_
  rw [←pow_mul,←sq]
  apply Nat.pow_le_pow_right (by decide)
  have a := square_growth (Nat.log 2 n) (Nat.log_pos (by decide) (by omega))
  have b := Nat.pow_log_le_self 2 pos.ne'
  change (Nat.log 2 n+1)^2 ≤ _
  omega

variable [Fintype X] [Nonempty X] [IsSolvable J]

theorem primitive_exp [IsPreprimitive J X] [Nontrivial J] :
    permWeight.total J ≤ 4*((Fintype.card X : ℝ)-1) := by
  have p := Nat.card_pos (α := X)
  have bound := (primitive_rough (J := J)).trans (rough_exp _ p)
  have b : (1:ℝ) < 2 := by norm_num
  have h := Real.logb_le_logb_of_le b (by exact_mod_cast Nat.card_pos (α := J))
    (show (Nat.card J : ℝ) ≤ (2:ℝ)^(4*(Nat.card X-1)) by exact_mod_cast bound)
  rw [Real.logb_pow,Real.logb_self_eq_one (by norm_num),mul_one,
    Nat.cast_mul,Nat.cast_sub p,Nat.cast_one,Nat.card_eq_fintype_card (α := X)] at h
  rw [perm_soluble,bits,Nat.card_eq_fintype_card]
  norm_num at h
  exact h

theorem permutation_exp (J : Subgroup (Perm X)) [IsSolvable J] :
    permWeight.total J ≤ 4*((Fintype.card X : ℝ)-1) := by
  induction h : Fintype.card X using Nat.strong_induction_on generalizing X with
  | h m ih =>
    rcases subsingleton_or_nontrivial J with t|t
    · rw [(permWeight.series J).trivial]
      have hp : 1 ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by rw [← h]; exact Fintype.card_pos)
      linarith
    by_cases prim : MulAction.IsPreprimitive J X
    · rw [← h]
      exact primitive_exp
    obtain ⟨B,f,P,many,less⟩ := partition_of_nonprimitive prim
    haveI : Nontrivial B := Fintype.one_lt_card_iff_nontrivial.mp many
    rw [← h]
    apply perm_partition P
    · intro b
      haveI := P.one_fibre b
      haveI := solvable_of_surjective (P.part b).rangeRestrict_surjective
      exact ih _ ((fibre_smaller P many b).trans_eq h) _ rfl
    · haveI := solvable_of_surjective P.act.rangeRestrict_surjective
      exact ih _ (less.trans_eq h) _ rfl

end QIso.Soluble
