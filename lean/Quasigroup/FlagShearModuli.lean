import Quasigroup.FlagShearLayer
import Mathlib.Data.Nat.Squarefree

/-! Use exactly the distinct prime factors of the common squarefree exponent. Their sum is bounded by the product even for zero or one factors. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FlagShear
open Carry Wiring Shifts Short Schreier
universe u v w z
variable {G : Type u} [Group G] {I : Type v} {A : I → Axis.{w}} {ρ : G →* Changes A}
  {h s t n d : ℕ}

open Finset

theorem sum_bound (S : Finset ℕ) (le : ∀ p ∈ S, 2 ≤ p) :
    ∑ p ∈ S, p ≤ ∏ p ∈ S, p := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have y : 2 ≤ a := le _ (mem_insert_self a S)
    have m (p) (u : p ∈ S) := le p (mem_insert_of_mem u)
    rw [sum_insert ha,prod_insert ha]
    by_cases e : S = ∅
    · simp [e]
    have t : 2 ≤ ∏ p ∈ S, p := by
      have r : 1 ≤ S.card := card_pos.mpr (nonempty_iff_ne_empty.mpr e)
      have b : 2^S.card ≤ ∏ p ∈ S, p := by
        rw [←prod_const]
        exact prod_le_prod' m
      exact le_trans (by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) r) b
    nlinarith [ih m,Nat.mul_le_mul (show 2 ≤ a from y) t]

abbrev Primes (n : ℕ) := ↥n.primeFactors

theorem prime (p : Primes n) : p.val.Prime := (Nat.mem_primeFactors.mp p.property).1

theorem coprime : Pairwise fun x y : Primes n => x.val.Coprime y.val :=
  fun x y ne => (Nat.coprime_primes (prime x) (prime y)).mpr (fun h => ne (Subtype.ext h))

theorem product (sq : Squarefree n) : ∏ x : Primes n, x.val = n := by
  exact (Finset.prod_coe_sort (s := n.primeFactors) (f := fun x => x)).trans
    (Nat.prod_primeFactors_of_squarefree sq)

theorem sum_limit (sq : Squarefree n) : ∑ x : Primes n, x.val ≤ n := by
  refine (Finset.sum_coe_sort (s := n.primeFactors) (f := fun x => x)).trans_le ?_
  exact (sum_bound n.primeFactors (fun _ h => (Nat.mem_primeFactors.mp h).1.two_le)).trans_eq
    (Nat.prod_primeFactors_of_squarefree sq)

end QIso.FlagShear

