import Quasigroup.ForecastCosts
import Quasigroup.ForecastOutcome

/-! A cyclic short-word test has room to spare even with a word for every scalar multiplier. No enumeration of all functions on a vector space enters this count. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Forecast
open Finset Filter Fourier
open Cluster.Paper Numbering.Paper
universe u v w s t i j
variable {T d r k g u q m l e N : ℕ}
variable {η : ℝ}
open Score Predictor
variable {n M C : ℕ} (h : Costs T d η)

include h
theorem fit_digits : 2*budget d+T ≤ sparsity d ∧ 1 ≤ sparsity d := by
  have a := (powers h.window).1
  have y := h.window.cost
  have b : budget d ≤ cube d := by
    have v := Nat.pow_pos (side_positive h.window) (n := 3)
    have t := (Nat.le_mul_of_pos_right (single d+1) v).trans h.window.telescope
    have c := h.window.digits
    omega
  omega

theorem list_bound (a : M ≤ 2^budget d) (b : C ≤ 2^budget d) (m : n ≤ 2^T) :
    listSize n (threshold d) M C ≤ 2^(3*sparsity d) := by
  apply (Nat.mul_le_mul a (Nat.mul_le_mul b (Nat.mul_le_mul_right _ m))).trans
  rw [threshold,← pow_mul,← pow_add,← pow_add,← pow_add]
  have z := (fit_digits h).1
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem word_bound (a : M ≤ 2^budget d) (b : C ≤ 2^budget d) (m : n ≤ 2^T)
    (s : k ≤ budget d+1) :
    (1+n*listSize n (threshold d) M C)^k ≤ 2^densityBits d := by
  have z := fit_digits h
  have v : 1+n*listSize n (threshold d) M C ≤ 2^(5*sparsity d) := by
    have u := Nat.mul_le_mul m (list_bound h a b m)
    rw [← pow_add] at u
    have y := Nat.pow_le_pow_right (by decide : 0 < 2)
      (by omega : T+3*sparsity d+1 ≤ 5*sparsity d)
    rw [pow_succ] at y
    have t : 0 < 2^(T+3*sparsity d) := by positivity
    omega
  apply (Nat.pow_le_pow_left v _).trans
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  exact (Nat.mul_le_mul_left _ (show k ≤ 2*sparsity d by omega)).trans
    (le_trans (by apply le_of_eq; ring) h.words)

theorem diagonal_bound (a : M ≤ 2^budget d) : M ≤ 2^densityBits d := by
  have v := (powers h.window).2.1
  have z := h.window.density
  exact a.trans (Nat.pow_le_pow_right (by decide) (by omega))

end QIso.Forecast

