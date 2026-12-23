import Quasigroup.QuotientScanScale
import Quasigroup.PrimeCutsExcess

/-! The sum of the degrees at different primes is bounded by the input volume. Rows of dimension zero contribute zero even if the index set is large. -/
set_option autoImplicit false
namespace QIso.QuotientScan
open Short Subgroup
universe u v w
variable {G H : Type u} [Group G] [Group H]
set_option maxHeartbeats 470000
open Module Clifford Tensor Tensor.Problem Tensor.Problem.NaturalAction Finest
open FlagScan RowScan
variable {p d l c : ℕ} [Fact p.Prime] 
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1100000
open PrimeCuts Isolation
variable {I : Type u} [Fintype I] (D : I → Input G) 
    (R : ∀ i, Output (D i).X (D i).p l) 
    (E : ∀ i, (D i).Answer l)
    (ok : ∀ i, Valid (D i).p (D i).d l (R i) (E i))

theorem sum_prod {ι : Type u} (a b : ι → ℕ) (le : ∀ i, a i ≤ b i)
    (pos : ∀ i, 0 < b i) (strict : ∀ i, b i = 1 → a i = 0) (T : Finset ι) :
    ∑ i ∈ T, a i ≤ ∏ i ∈ T, b i := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi h =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi]
    by_cases k : b i = 1
    · simpa [strict i k,k]
    by_cases t : ∀ j ∈ T, b j = 1
    · rw [Finset.sum_eq_zero (fun j hj => strict j (t j hj)),
        Finset.prod_eq_one t,add_zero,mul_one]
      exact le i
    push Not at t
    obtain ⟨j,hj,f⟩ := t
    have z : b j ≤ ∏ r ∈ T, b r :=
      Finset.single_le_prod' (fun i _ => pos i) hj
    have e : 2 ≤ ∏ r ∈ T, b r := (show 2 ≤ b j by have := pos j; omega).trans z
    have g : 2 ≤ b i := by have := pos i; omega
    have w := le i
    nlinarith

omit [Fintype I] in
theorem at_one (i : I) : (D i).p ^ (D i).d = 1 → (D i).d = 0 := by
  intro h
  apply (Nat.pow_right_injective (Fact.out : (D i).p.Prime).one_lt)
  simpa only [pow_zero] using h

include ok
theorem sizes :
    (∑ i, (R i).data.points.length) ≤ ∑ i, (D i).d ∧
    (∑ i, Nat.card (R i).data.X) ≤ PrimeCuts.volume D := by
  refine ⟨Finset.sum_le_sum (fun i _ => (ok i).fits.length),?_⟩
  exact sum_prod _ _ (fun i => (ok i).fits.degree)
    (fun i => Nat.pow_pos (Fact.out : (D i).p.Prime).pos)
    (fun i h => (ok i).fits.zero (at_one D i h)) _

end QIso.QuotientScan

