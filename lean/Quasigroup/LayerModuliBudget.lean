import Quasigroup.LayerModuliParts

/-! The sum of digit counts is bounded by the binary logarithm of the section order. For nontrivial coordinates the graph width is also bounded by that order. -/
set_option autoImplicit false
namespace QIso.LayerModuli
open Separation
universe u v
variable {P : Finset ℕ} {d : ℕ} (cap : Cap P d) (q : ℕ)
set_option maxHeartbeats 690000

def bill (P : Finset ℕ) (d q : ℕ) := ∑ i, digits P d q i

theorem sum_le_product {I : Type*} [DecidableEq I] (f : I → ℕ) (h : ∀ i, 2 ≤ f i)
    (T : Finset I) : ∑ i ∈ T, f i ≤ ∏ i ∈ T, f i := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T n ih =>
    rw [Finset.sum_insert n,Finset.prod_insert n]
    rcases T.eq_empty_or_nonempty with rfl|⟨j,hj⟩
    · simp
    have b := (h j).trans ((Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) hj).trans ih)
    have p := Nat.mul_le_mul_left (f i) b
    have r := Nat.mul_le_mul_right (∏ j ∈ T, f j) (h i)
    omega

include cap

theorem width_order : ∑ i, parts P d q i ≤ period P d q :=
  sum_le_product _ (at_least_two cap q) _

theorem room : 2 ^ bill P d q ≤ period P d q := by
  rw [bill,←Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod' ?_
  intro i _
  exact (Nat.pow_le_pow_left (prime cap q i).two_le _).trans (prime_power cap q i).ge

theorem divides_order : period P d q ∣ q := by rw [period_eq cap]; exact Nat.gcd_dvd_left _ _

theorem allowance (h : 0 < q) : 2 ^ bill P d q ≤ q :=
  (room cap q).trans (Nat.le_of_dvd h (divides_order cap q))

theorem log_bound (h : 0 < q) : bill P d q ≤ Nat.log 2 q :=
  Nat.le_log_of_pow_le (by decide) (allowance cap q h)

end QIso.LayerModuli

