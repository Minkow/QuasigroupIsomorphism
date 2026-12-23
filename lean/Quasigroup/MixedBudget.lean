import Quasigroup.KernelCount

/-! A whole enumeration is reserved only at a terminal call. Orbit
splits are charged per visited leaf. Invariant splits are additive. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Mixed
open Soluble.Linear Tensor
universe u v w
variable {M : Type v} [AddCommGroup M] [Finite M] {U : AddSubgroup M}
    {D : Type u} [Group D] [DistribMulAction D M]
    {a b k n N : ℕ}

def width (M : Type*) := Nat.log 2 (Nat.card M)

def maxImage (N n : ℕ) := ((n+1)*(n+1))^10*N

def budget (N n : ℕ) := n^11 * (1 + maxImage N n)

theorem width_small (M : Type*) : Nat.card M ≤ 2^(width M+1) :=
  (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le

theorem width_pos (M : Type*) [Nontrivial M] [Finite M] : 0 < width M :=
  Nat.log_pos (by decide) Finite.one_lt_card

theorem width_split (U : AddSubgroup M) : width (M ⧸ U) + width U ≤ width M := by
  apply Nat.le_log_of_pow_le (by decide : 1 < 2)
  rw [pow_add,U.card_eq_card_quotient_mul_card_addSubgroup]
  exact Nat.mul_le_mul (Nat.pow_log_le_self 2 Nat.card_pos.ne')
    (Nat.pow_log_le_self 2 Nat.card_pos.ne')

theorem smaller (nz : U ≠ ⊥) (lt : U ≠ ⊤) :
    width U < width M ∧ width (M ⧸ U) < width M := by
  letI := (AddSubgroup.nontrivial_iff_ne_bot _).mpr nz
  haveI : Nontrivial (M ⧸ U) := by
    by_contra! sub
    exact lt (AddSubgroup.index_eq_one.mp (U.index_eq_card.trans Nat.card_unique))
  have u := width_pos U
  have q := width_pos (M ⧸ U)
  have s := width_split U
  omega

theorem width_blocks (z : OrbitSum (additiveRep D M) U) :
    Fintype.card (Family (additiveRep D M) U) * width U ≤ width M := by
  apply Nat.le_log_of_pow_le (by decide : 1 < 2)
  rw [Nat.mul_comm,pow_mul,←z.card]
  exact Nat.pow_le_pow_left (Nat.pow_log_le_self 2 Nat.card_pos.ne') _

theorem increase (h : a ≤ n) : maxImage N a ≤ maxImage N n := by
  unfold maxImage
  gcongr

theorem additive (h : a+b ≤ n) : budget N a + budget N b ≤ budget N n := by
  have x : a ≤ n := by omega
  have y : b ≤ n := by omega
  have t : a^11+b^11 ≤ n^11 := by
    rw [pow_succ a 10,pow_succ b 10,pow_succ n 10]
    refine (Nat.add_le_add (Nat.mul_le_mul_right a (Nat.pow_le_pow_left x 10))
      (Nat.mul_le_mul_right b (Nat.pow_le_pow_left y 10))).trans ?_
    rw [←mul_add]
    exact Nat.mul_le_mul_left _ h
  unfold budget
  refine (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add_left (increase x) 1))
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left (increase y) 1))).trans ?_
  rw [←add_mul]
  exact Nat.mul_le_mul_right _ t

theorem per_block (h : k*a ≤ n) (pos : 0 < k) :
    k^11 * budget N a ≤ budget N n := by
  have t := (Nat.le_mul_of_pos_left a pos).trans h
  rw [budget,budget,←mul_assoc,←mul_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left h _) (Nat.add_le_add_left (increase t) 1)

theorem terminal_cost (pos : 0 < n) : 1 + maxImage N n ≤ budget N n :=
  Nat.le_mul_of_pos_left _ (pow_pos pos _)

end QIso.Mixed
