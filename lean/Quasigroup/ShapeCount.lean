import Quasigroup.MinimizedBudget

/-! Candidates seen up to the first successful length. The entire
sum of earlier tests is smaller than its last level. -/
noncomputable section
set_option autoImplicit false
open scoped Classical Matrix
namespace QIso.SmallIndex
open Matrix (SpecialLinearGroup)
open BlockTest BlockTest.Standard
attribute [local instance] naturalAction contra
universe u v w t r
variable {I : Type t} [Fintype I]
open PairedProjection Position Short
variable (K : I → Type u) [∀ i, Field (K i)] [∀ i, Finite (K i)]
  (N : I → Type v) [∀ i, Fintype (N i)] [∀ i, DecidableEq (N i)]

omit [Fintype I] [∀ i, DecidableEq (N i)] in
theorem count_smaller (i : I) (pos : 0 < Fintype.card (N i)) (s : ℕ) :
    ∑ j ∈ Finset.range s, Nat.card (Slot K N i j) < Nat.card (Slot K N i s) := by
  simp only [slot_card,pow_mul]
  exact Nat.geomSum_lt (Nat.one_lt_pow (by decide : 2 ≠ 0)
    (Nat.one_lt_pow pos.ne' Finite.one_lt_card)) (fun _ h => Finset.mem_range.mp h)

omit [∀ i, DecidableEq (N i)] in
theorem count_slot (s : I → ℕ) (i : I) : Nat.card (Slot K N i (s i)) ≤ Nat.card (Shape K N s) := by
  rw [Shape,Nat.card_pi]
  exact Finset.single_le_prod' (f := fun j => Nat.card (Slot K N j (s j))) (fun j _ => by
    simp only [slot_card]
    exact pow_pos (pow_pos Nat.card_pos _) _) (Finset.mem_univ i)

omit [∀ i, DecidableEq (N i)] in
theorem count_candidates (s : I → ℕ) [∀ i s, Fintype (Slot K N i s)]
    (ys : ∀ i s, List (Slot K N i s)) (nd : ∀ i j, (ys i j).Nodup)
    (pos : ∀ i, 0 < Fintype.card (N i)) :
    ∑ i, ∑ j ∈ Finset.range (s i+1), (ys i j).length ≤
      Fintype.card I * (2 * Nat.card (Shape K N s)) := by
  rw [← Finset.card_univ,←smul_eq_mul]
  apply Finset.sum_le_card_nsmul
  intro i _
  refine (Finset.sum_le_sum (fun j _ => (nd i j).length_le_card)).trans ?_
  simp only [← Nat.card_eq_fintype_card, Finset.sum_range_succ,two_mul]
  have h := count_slot K N s i
  exact Nat.add_le_add ((count_smaller K N i (pos i) _).le.trans h) h

omit [∀ i, DecidableEq (N i)] in
theorem count_arity (s : I → ℕ) (m : ℕ)
    (bits : ∀ i, 2^m ≤ Nat.card (K i) ^ Fintype.card (N i)) :
    2 ^ (m * ∑ i, 2*s i) ≤ Nat.card (Shape K N s) := by
  rw [pow_mul,←Finset.prod_pow_eq_pow_sum,Shape,Nat.card_pi]
  exact Finset.prod_le_prod' fun i _ => by
    rw [slot_card]
    exact Nat.pow_le_pow_left (bits i) _

end QIso.SmallIndex
