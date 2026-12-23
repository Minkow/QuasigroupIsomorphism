import Quasigroup.CyclicDual

/-! An integer formula for a Ramanujan sum, using only prime divisors, subset enumeration and cyclic multiplication. It also handles non-squarefree moduli. -/
set_option autoImplicit false
namespace QIso.Fourier.Score
open Finset
universe u v w t
variable {n : ℕ} [NeZero n]

def kernel (n : ℕ) (S : Finset ℕ) : AddSubgroup (ZMod n) where
  carrier := {u | ∀ p ∈ S, ((n/p:ℕ) : ZMod n)*u = 0}
  zero_mem' p _ := mul_zero _
  add_mem' {x y} a b p h := by rw [mul_add,a p h,b p h,zero_add]
  neg_mem' {x} a p h := by rw [mul_neg,a p h,neg_zero]

instance memKernel (n : ℕ) (S : Finset ℕ) :
    DecidablePred (fun u : ZMod n => u ∈ kernel n S) :=
  fun u => inferInstanceAs (Decidable (∀ p ∈ S, ((n/p:ℕ) : ZMod n)*u = 0))

def piece (t : ZMod n) (S : Finset ℕ) : ℤ :=
  if ∀ u : kernel n S, u.val*t = 0 then Fintype.card (kernel n S) else 0

def weight (t : ZMod n) : ℤ :=
  ∑ S ∈ n.primeFactors.powerset, (-1:ℤ)^S.card * piece t S

theorem terms (n : ℕ) [NeZero n] : n.primeFactors.powerset.card ≤ n := by
  rw [card_powerset,← prod_const]
  exact (prod_le_prod' (fun _ h => (Nat.mem_primeFactors.mp h).1.two_le)).trans
    (Nat.le_of_dvd (NeZero.pos n) (Nat.prod_primeFactors_dvd n))

theorem test (u : ZMod n) {p : ℕ} (h : p ∈ n.primeFactors) :
    ((n/p:ℕ) : ZMod n)*u = 0 ↔ p ∣ u.val := by
  obtain ⟨a,b,c⟩ := Nat.mem_primeFactors.mp h
  have v := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero c) b) a.pos
  have e : n ∣ n/p*u.val ↔ p ∣ u.val := by
    have r := Nat.mul_dvd_mul_iff_left (b := p) (c := u.val) v
    rwa [Nat.div_mul_cancel b] at r
  rw [← e,← ZMod.natCast_eq_zero_iff,Nat.cast_mul,ZMod.natCast_zmod_val]

end QIso.Fourier.Score

