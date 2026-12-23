import Quasigroup.LayerModuliClip

/-! Every retained coordinate is a nontrivial prime power, and the coordinates are still pairwise coprime. Its digit count can be read by an integer logarithm. -/
set_option autoImplicit false
namespace QIso.LayerModuli
open Separation
universe u v
variable {P : Finset ℕ} {d : ℕ} (cap : Cap P d) (q : ℕ)
set_option maxHeartbeats 690000

variable (i : active P d q)

def digits (P : Finset ℕ) (d q : ℕ) (i : active P d q) :=
  Nat.log i.val (parts P d q i)

theorem divides : parts P d q i ∣ modes P d ⟨i.val,mem q i⟩ := Nat.gcd_dvd_right _ _

include cap

theorem positive : 0 < parts P d q i := Nat.gcd_pos_of_pos_right _ (cap.positive_mode ⟨i.val,mem q i⟩)

theorem at_least_two : 2 ≤ parts P d q i :=
  Nat.lt_of_le_of_ne (positive cap q i) (Ne.symm (Finset.mem_filter.mp i.property).2)

theorem bounded : parts P d q i ≤ d :=
  (Nat.le_of_dvd (cap.positive_mode _) (divides q i)).trans (cap.maximum _)

theorem prime : Nat.Prime i.val := cap.primes _ (mem q i)

theorem prime_power : parts P d q i = i.val ^ digits P d q i := by
  have h : parts P d q i ∣ i.val ^ Nat.log i.val d := divides q i
  obtain ⟨k,_,e⟩ := (Nat.dvd_prime_pow (prime cap q i)).mp h
  rw [digits,e,Nat.log_pow (prime cap q i).one_lt]

theorem coprime : Pairwise fun i j => (parts P d q i).Coprime (parts P d q j) :=
  fun i j ne => Nat.Coprime.of_dvd (divides q i) (divides q j)
    (cap.coprime fun e => ne (Subtype.ext (congrArg (fun p : P => p.val) e)))

theorem width : ∑ i, parts P d q i ≤ P.card*d := by
  have h := Finset.sum_le_card_nsmul Finset.univ (parts P d q) d (fun i _ => bounded cap q i)
  rw [Finset.card_univ,Fintype.card_coe,smul_eq_mul] at h
  exact h.trans (Nat.mul_le_mul_right _ (Finset.card_le_card (subset q)))

end QIso.LayerModuli

