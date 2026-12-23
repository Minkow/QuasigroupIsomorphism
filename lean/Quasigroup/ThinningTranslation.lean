import Quasigroup.ThinningSpectrum

/-! The first and second moments force a translate. A single quadratic inequality replaces two separate tail estimates. -/
noncomputable section
open scoped Classical ComplexConjugate
set_option autoImplicit false
namespace QIso.Thinning
open Finset Fourier Fourier.Score Energy
universe u v w t
variable {X : Type u} [AddCommGroup X] [DecidableEq X] [Fintype X]
  {Y : Type v} [AddCommGroup Y] [DecidableEq Y] [Fintype Y]
  (A : Finset X) {B : Finset Y} {p : ℕ}
open Shifts Fourier.Predictor
variable [Fact p.Prime] [Module (ZMod p) X]

theorem collision :
    mean (fun h => mass (cut A h)^2) ≤ (num (band A p)+1)*(mass A^2)^2 := by
  let f := complex (mark A)
  let S := band A p
  calc
    _ = ∑ χ, ‖hat f χ‖^4 := moment2 A
    _ ≤ ∑ χ, ((if χ ∈ S then (1:ℝ) else 0)+‖hat f χ‖^2)*mass A^4 := by
      apply sum_le_sum
      intro χ _
      by_cases h : χ ∈ S
      · rw [if_pos h]
        exact (pow_le_pow_left₀ (norm_nonneg _) (ceiling A χ) 4).trans
          (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (sq_nonneg _)))
      rw [if_neg h,zero_add,show ‖hat f χ‖^4 = ‖hat f χ‖^2*‖hat f χ‖^2 by ring]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact (pow_le_pow_left₀ (norm_nonneg _) (outside A h).le 2).trans_eq (by ring)
    _ ≤ _ := by
      rw [← sum_mul,sum_add_distrib,parseval,← sum_filter,sum_const,
        nsmul_eq_mul,mul_one,show univ.filter (fun χ => χ ∈ S) = S by ext; simp,
        ← pow_mul]
      exact mul_le_mul_of_nonneg_right (add_le_add le_rfl (binary A).energy_bound)
        (by positivity)

omit [Fact p.Prime] [Module (ZMod p) X] [DecidableEq X] [AddCommGroup X] in
theorem moderate [Nonempty X] (z : X → ℝ) {m K : ℝ} (pos : 0 < m) (k : 0 < K)
    (a : mean z = m) (b : mean (fun x => z x^2) ≤ K*m^2) :
    ∃ x, m ≤ 2*z x ∧ z x ≤ 4*K*m := by
  by_contra! fail
  have u (x : X) : 4*K*m*z x ≤ 2*K*m^2+z x^2 := by
    by_cases v : m ≤ 2*z x
    · have w := fail x v
      have t : 0 ≤ z x := by linarith
      nlinarith [mul_le_mul_of_nonneg_right w.le t,mul_nonneg k.le (sq_nonneg m)]
    have t := mul_le_mul_of_nonneg_left (not_le.mp v).le (show 0 ≤ 2*K*m by positivity)
    nlinarith [sq_nonneg (z x)]
  have y := mean_le u
  rw [mean_left,a,mean_add,mean_const] at y
  nlinarith [show 0 < K*m^2 by positivity]

theorem translate (ne : A.Nonempty) :
    ∃ h, mass A^2 ≤ 2*mass (cut A h) ∧
      mass (cut A h) ≤ 4*(num (band A p)+1)*mass A^2 :=
  moderate _ (pow_pos (mass_pos _ ne) 2) (by have c := num_zero (band A p); linarith)
    (moment1 A) (collision A)

end QIso.Thinning

