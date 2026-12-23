import Quasigroup.IdealPowers
import Quasigroup.ShortList

/-! No repeated ideal can precede the first zero power. The number
of affine lifting stages is bounded by the log of the algebra size. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Congruence.Filtration
open TwoSidedIdeal
universe u
variable {R : Type u} [Ring R] (I : TwoSidedIdeal R)

def additive : AddSubgroup R where
  carrier := I
  zero_mem' := I.zero_mem
  add_mem' := I.add_mem
  neg_mem' := I.neg_mem

theorem strict (J : TwoSidedIdeal R) (h : I < J) :
    additive I < additive J := ⟨h.le,fun e => h.not_ge e⟩

theorem rigid (n : ℕ) (eq : power I (n+1) = power I n) (j : ℕ) :
    power I (n+j) = power I n := by
  induction j with
  | zero => rfl
  | succ j ih => rw [← Nat.add_assoc,power,ih]; exact eq

variable [Finite R]

theorem halves (n : ℕ) (ne : power I (n+1) ≠ power I n) :
    2*Nat.card (additive (power I (n+1))) ≤ Nat.card (additive (power I n)) := by
  have h := strict _ _ (lt_of_le_of_ne (down I n) ne)
  let g (k : ℕ) := (additive (power I k)).toSubgroup
  have lt : g (n+1) < g n := ⟨h.le,fun l => h.not_ge l⟩
  letI : Finite (Multiplicative R) := Finite.of_equiv R Multiplicative.ofAdd
  exact Short.doubles lt

theorem length_bound (k : ℕ) (last : power I k = ⊥)
    (first : ∀ j < k, power I j ≠ ⊥) :
    2^k ≤ Nat.card R := by
  have st (j : ℕ) (lt : j < k) : power I (j+1) ≠ power I j := by
    intro eq
    have h := rigid I j eq (k-j)
    rw [Nat.add_sub_of_le lt.le,last] at h
    exact first j lt h.symm
  have cap (j : ℕ) (le : j ≤ k) :
      2^j * Nat.card (additive (power I j)) ≤ Nat.card R := by
    induction j with
    | zero =>
      rw [pow_zero,one_mul]
      exact Nat.card_le_card_of_injective _ Subtype.val_injective
    | succ j ih =>
      rw [pow_succ,mul_assoc]
      exact (Nat.mul_le_mul_left _ (halves I j (st j le))).trans (ih (Nat.le_of_succ_le le))
  exact (Nat.le_mul_of_pos_right _ Nat.card_pos).trans (cap k le_rfl)

theorem depth (nil : ∃ k, power I k = ⊥) :
    ∃ k, power I k = ⊥ ∧ k ≤ Nat.log2 (Nat.card R) := by
  let k := Nat.find nil
  have le := length_bound I k (Nat.find_spec nil) (fun j lt => Nat.find_min nil lt)
  have b := le.trans_lt (Nat.lt_log2_self (n := Nat.card R))
  refine ⟨k,Nat.find_spec nil,?_⟩
  exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp b)

end QIso.Congruence.Filtration
