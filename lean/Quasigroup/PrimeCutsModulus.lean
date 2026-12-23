import Quasigroup.PrimeCutsAxes

/-! Repeated occurrences of a prime are charged once in the common modulus. The product of the extension-field orders dominates it without any separation assumption. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.PrimeCuts
open Module Subgroup Tensor Tensor.Problem Clifford Finest Isolation
universe u v w
variable {G : Type u} [Group G] {l a b c : ℕ}
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 900000
variable {I : Type u} [Fintype I] (D : I → Input G)
variable (B : ∀ i, (D i).Answer l)

open Separation
variable {q : ℕ}

open Carry Wiring ExplicitPosition
variable {k h : ℕ}

omit [Fintype I] in
theorem primes_once (p : I → ℕ) (pos : ∀ i, 1 ≤ p i) (U : Finset I) :
    (∏ q ∈ U.image p, q) ≤ ∏ i ∈ U, p i := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert i U out ih =>
    rw [Finset.image_insert,Finset.prod_insert out]
    by_cases t : p i ∈ U.image p
    · rw [Finset.insert_eq_of_mem t]
      exact ih.trans (Nat.le_mul_of_pos_left _ (pos i))
    rw [Finset.prod_insert t]
    exact Nat.mul_le_mul_left _ ih

theorem modulus : FlagRun.modulus (axes D B) ≤
    ∏ i, (D i).p ^ (∑ j, ((B i).A.T j).degree) := by
  apply (primes_once (fun x : rows D B => (axes D B x).p)
    (fun x => (axes D B x).prime.pos) Finset.univ).trans
  rw [Fintype.prod_sigma]
  apply Finset.prod_le_prod'
  intro i _
  rw [←Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_le_prod'
  intro j _
  rw [each_prime]
  exact Nat.le_self_pow ((B i).A.T j).positive.ne' _

theorem log_modulus (h : (∏ i, (D i).p ^ (∑ j, ((B i).A.T j).degree)) ≤ 2^a) :
    Real.logb 2 (FlagRun.modulus (axes D B)) ≤ (a:ℝ) := by
  have p := (FlagRun.squarefree (axes D B)).ne_zero.bot_lt
  rw [Real.logb_le_iff_le_rpow (by norm_num) (Nat.cast_pos.mpr p),Real.rpow_natCast]
  exact_mod_cast (modulus D B).trans h

end QIso.PrimeCuts

