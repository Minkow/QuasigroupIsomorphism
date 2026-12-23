import Quasigroup.LayerModuliSection
import Quasigroup.CentralWeight

/-! One bound covers all of the layers and all primes together. A residual factor in the inequality permits any stopping depth. -/
set_option autoImplicit false
namespace QIso.LayerModuli
open Separation
universe u v
variable {P : Finset ℕ} {d : ℕ} (cap : Cap P d) (q : ℕ)
set_option maxHeartbeats 690000
open Shifts NormalSection Subgroup
variable {G : Type u} [Group G] [Finite G] {H N : Subgroup G}
open Finset
variable {n : ℕ → ℕ}
    (key : ∀ i, n i = Nat.card (Q (derived H (i+1)) (derived H i)))

include key
omit [Finite G] in
theorem cancel (i : ℕ) : n i * Nat.card (derived H (i+1)) = Nat.card (derived H i) := by
  rw [key]
  have h := ratio (commutator_le_self (derived H i))
  rw [Subgroup.index_eq_card] at h
  exact h

include cap

theorem combined (t : ℕ) :
    2 ^ (∑ i ∈ range t, bill P d (n i)) * Nat.card (derived H t) ≤ Nat.card H := by
  induction t with
  | zero => simp [derived]
  | succ t ih =>
    rw [sum_range_succ,pow_add,Nat.mul_assoc]
    have h := allowance cap (n t) (by rw [key]; exact Nat.card_pos)
    apply le_trans _ ih
    apply Nat.mul_le_mul_left
    exact (Nat.mul_le_mul_right _ h).trans (cancel key t).le

theorem total (t : ℕ) :
    (∑ i ∈ range t, bill P d (n i)) ≤ Nat.log 2 (Nat.card H) :=
  Nat.le_log_of_pow_le (by decide)
    ((Nat.le_mul_of_pos_right _ Nat.card_pos).trans (combined cap key t))

end QIso.LayerModuli

