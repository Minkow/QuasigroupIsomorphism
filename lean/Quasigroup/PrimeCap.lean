import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! One exponent for all layers. Only the original degree and a
set of possible primes are used. A prime absent from a given layer
may still be included. -/
set_option autoImplicit false
namespace QIso.Separation
open Finset
universe u v
variable {d : ℕ} {P : Finset ℕ}

structure Cap (P : Finset ℕ) (d : ℕ) : Prop where
  primes : ∀ p ∈ P, Nat.Prime p
  positive : 0 < d

def limit (d p : ℕ) := p ^ Nat.log p d
def modes (P : Finset ℕ) (d : ℕ) (i : P) := limit d i.val
def common (P : Finset ℕ) (d : ℕ) := ∏ i : P, modes P d i

namespace Cap
variable (h : Cap P d)
include h

theorem positive_mode (i : P) : 0 < modes P d i :=
  pow_pos (h.primes _ i.property).pos _

theorem coprime : Pairwise fun i j => (modes P d i).Coprime (modes P d j) :=
  fun i j ne => Nat.Coprime.pow _ _ ((Nat.coprime_primes (h.primes _ i.property)
    (h.primes _ j.property)).mpr (fun e => ne (Subtype.ext e)))

theorem maximum (i : P) : modes P d i ≤ d := Nat.pow_log_le_self _ h.positive.ne'

theorem sum : ∑ i : P, modes P d i ≤ P.card*d := by
  have t := Finset.sum_le_card_nsmul univ (modes P d) d (fun i _ => h.maximum i)
  simpa only [card_univ,Fintype.card_coe,smul_eq_mul] using t

theorem product : common P d ≤ d^P.card := by
  have t : common P d ≤ ∏ _i : P, d :=
    Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun i _ => h.maximum i)
  simpa only [Finset.prod_const,card_univ,Fintype.card_coe] using t

omit h in
theorem period {a : ℕ} (nz : a ≠ 0) (small : a ≤ d) (inP : a.primeFactors ⊆ P) :
    a ∣ common P d := by
  have e : ∏ p ∈ a.primeFactors, p ^ a.factorization p = a :=
    Nat.factorization_prod_pow_eq_self nz
  have f : common P d = ∏ p ∈ P, limit d p := by
    rw [common,Finset.univ_eq_attach P]
    exact Finset.prod_attach P (limit d)
  rw [f]
  refine dvd_trans (b := ∏ p ∈ a.primeFactors, limit d p) ?_
    (prod_dvd_prod_of_subset _ _ _ inP)
  refine (dvd_of_eq e.symm).trans (prod_dvd_prod_of_dvd _ _ ?_)
  intro p m
  have t : p ^ a.factorization p ∣ a :=
    (dvd_prod_of_mem (fun q => q ^ a.factorization q) m).trans (dvd_of_eq e)
  exact pow_dvd_pow _ (Nat.le_log_of_pow_le (Nat.prime_of_mem_primeFactors m).one_lt
    ((Nat.le_of_dvd (Nat.pos_of_ne_zero nz) t).trans small))

end Cap

end QIso.Separation
