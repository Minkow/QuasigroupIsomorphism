import Quasigroup.EnergyChunk

/-! The finite-set version of the full-group optimizer, with the observed doubling constant and the ratio of the two population sizes kept in ordinary units. -/
noncomputable section
set_option autoImplicit false
open scoped Classical Pointwise
namespace QIso.Energy
open Finset
universe u v w t
variable {A : Type u} [AddCommGroup A] [Fintype A]
  (S : Finset A)

open Entropy

omit [Fintype A] in
theorem difference :
    Nat.card (Set.range (Law.minus (fun x : S => x.val) (fun x : S => x.val))) =
      (S-S).card := by
  have e : Set.range (Law.minus (fun x : S => x.val) (fun x : S => x.val)) =
      ↑(S-S : Finset A) := by
    ext y
    constructor
    · rintro ⟨⟨u,v⟩,rfl⟩
      exact mem_sub.mpr ⟨u.val,u.property,v.val,v.property,rfl⟩
    · intro h
      obtain ⟨u,a,v,b,rfl⟩ := mem_sub.mp h
      exact ⟨(⟨u,a⟩,⟨v,b⟩),rfl⟩
  rw [e,Nat.card_coe_set_eq,Set.ncard_coe_finset]

omit [Fintype A] in
theorem deficit [Nonempty S] {D : ℝ} (p : 0 < D) (h : num (S-S) ≤ D * num S) :
    doublingDeficit (fun x : S => x.val) ≤ Real.logb 2 D := by
  have t : S.Nonempty := Finset.nonempty_coe_sort.mp ‹Nonempty S›
  have w : (S-S : Finset A).Nonempty := by
    obtain ⟨x,v⟩ := t
    exact ⟨_,mem_sub.mpr ⟨x,v,x,v,rfl⟩⟩
  have e := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (num_pos.mpr w) h
  rw [Real.logb_mul p.ne' (num_pos.mpr t).ne'] at e
  rw [doublingDeficit,logValues,difference,Fintype.card_coe]
  exact sub_le_iff_le_add.mpr e

structure Scale (A : Type*) [AddCommGroup A] [Fintype A] where
  m : ℕ
  positive : 0 < m
  kills : ∀ x : A, m • x = 0
  L : ℕ
  nonzero : 0 < L
  small : m ≤ 2^L
  n : ℝ
  base : 1 ≤ n
  size : Real.logb 2 (Fintype.card A) ≤ n

variable (B : Scale A)

def Scale.factor := 512*((B.L : ℝ) + Real.logb 2 (B.n+2))

theorem Scale.pos : 0 ≤ B.factor :=
  mul_nonneg (by norm_num) (add_nonneg (Nat.cast_nonneg _)
    (Real.logb_nonneg (by norm_num) (by linarith [B.base])))

theorem local_piece [Nonempty S] {D : ℝ} (p : 0 < D) (h : num (S-S) ≤ D * num S) :
    ∃ H : AddSubgroup A, ∃ x ∈ S,
      num S * Nat.card H ≤ D^B.factor * num (cut S H x)^2 := by
  letI : NeZero B.m := ⟨B.positive.ne'⟩
  let X (x : S) := x.val
  obtain ⟨H,⟨_,_,_,t⟩,_⟩ := full_group X Subtype.val_injective B.kills B.L B.nonzero
    B.small B.n B.base B.size
  have d : value X H ≤ Real.logb 2 D * B.factor :=
    (t.trans (mul_le_mul_of_nonneg_left (deficit S p h) B.pos)).trans_eq (mul_comm _ _)
  obtain ⟨x,u,e⟩ := concentrated S H
  have l := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) d
  rw [Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),Real.rpow_logb (by norm_num) (by norm_num) p] at l
  exact ⟨H,x,u,e.trans (mul_le_mul_of_nonneg_right l (sq_nonneg _))⟩

end QIso.Energy

