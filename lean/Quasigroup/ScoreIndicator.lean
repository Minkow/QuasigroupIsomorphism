import Quasigroup.ScoreSieve

/-! Inclusion and exclusion on the distinct prime divisors selects precisely the units. The empty set of prime divisors is permitted. -/
noncomputable section
set_option autoImplicit false
namespace QIso.Fourier.Score
open Finset
universe u v w t
variable {n : ℕ} [NeZero n]
open Shifts
open scoped ComplexConjugate

theorem allowed (u : ZMod n) :
    IsUnit u ↔ ∀ p ∈ n.primeFactors, ((n/p:ℕ):ZMod n)*u ≠ 0 := by
  have e : IsUnit u ↔ u.val.Coprime n := by
    simpa only [ZMod.natCast_zmod_val] using ZMod.isUnit_iff_coprime u.val n
  rw [e]
  constructor
  · intro h p v c
    obtain ⟨a,b,_⟩ := Nat.mem_primeFactors.mp v
    exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,a,(test u v).mp c,b⟩ h
  intro h
  by_contra! j
  obtain ⟨p,a,b,c⟩ := Nat.Prime.not_coprime_iff_dvd.mp j
  have d := Nat.mem_primeFactors.mpr ⟨a,c,NeZero.ne n⟩
  exact h p d ((test u d).mpr b)

theorem expand (u : ZMod n) :
    (if IsUnit u then (1:ℂ) else 0) =
    ∑ S ∈ n.primeFactors.powerset, (-1:ℂ)^S.card * (if u ∈ kernel n S then 1 else 0) := by
  let g := fun p : ℕ => if ((n/p:ℕ):ZMod n)*u = 0 then (1:ℂ) else 0
  have v : (if IsUnit u then (1:ℂ) else 0) = ∏ p ∈ n.primeFactors, (1-g p) := by
    have t (p : ℕ) : 1-g p = (if ((n/p:ℕ):ZMod n)*u ≠ 0 then (1:ℂ) else 0) := by
      simp only [g]
      split <;> simp_all
    simp only [t,prod_boole,allowed]
  rw [v,prod_sub (fun _ => (1:ℂ))]
  refine sum_congr rfl fun S _ => ?_
  simp only [prod_const_one,mul_one,g,prod_boole]
  rfl

end QIso.Fourier.Score

