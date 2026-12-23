import Quasigroup.ForecastDyadic
import Quasigroup.ForecastWindow

/-! One real inequality handles the exceptional directions, the off-graph square and the sum over all graphs. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Forecast
open Finset Filter Fourier
open Cluster.Paper Numbering.Paper
universe u v w s t i j
variable {T d r k g u q m l e N : ℕ}

theorem three_terms {A B L ρ : ℝ} (a : A ≤ L) (b : B ≤ L)
    (z : 0 ≤ B) (l : 1 ≤ L) (h : 0 ≤ ρ) (m : ρ ≤ 1) :
    A*ρ + ((1+3*B)*ρ)^2 + B*(4*ρ^2) ≤ 32*L^2*ρ := by
  have u : L ≤ L^2 := by nlinarith
  have v : ρ^2 ≤ ρ := by nlinarith
  have w : (1+3*B)^2 ≤ (4*L)^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have c : B*(4*ρ^2) ≤ L^2*(4*ρ) :=
    mul_le_mul (b.trans u) (by linarith) (by positivity) (sq_nonneg L)
  rw [mul_pow]
  linarith [mul_le_mul_of_nonneg_right (a.trans u) h,
    mul_le_mul w v (sq_nonneg ρ) (sq_nonneg (4*L)),
    mul_nonneg (sq_nonneg L) h]

theorem sum_error (a : m ≤ 2^k) (b : N ≤ 2^k) (c : 5+2*k+8*e ≤ u) :
    m*dyadic u + ((1+3*(N:ℝ))*dyadic u)^2 + N*(4*(dyadic u)^2) ≤ (dyadic e)^8 := by
  apply (three_terms (by exact_mod_cast a : (m:ℝ) ≤ 2^k)
    (by exact_mod_cast b) (by positivity) (one_le_pow₀ (by norm_num)) (dyadic_pos u).le
    (le_one u)).trans
  rw [← power]
  refine pay (k := 5+2*k) ?_ (by rw [mul_comm e 8]; exact c)
  rw [pow_add,mul_comm 2 k,pow_mul]
  norm_num

theorem skew_error (c : 8*u ≤ g) :
    (Assembly.radius g)^2 ≤ (4*(dyadic u)^2)^4 := by
  have a : Assembly.radius g ≤ dyadic u^4 := by
    rw [← power]
    exact anti (by omega : u*4 ≤ g/2)
  calc
    _ ≤ (dyadic u^4)^2 := pow_le_pow_left₀ (dyadic_pos _).le a _
    _ = ((dyadic u)^2)^4 := by ring
    _ ≤ _ := pow_le_pow_left₀ (sq_nonneg _) (by nlinarith [sq_nonneg (dyadic u)]) _

end QIso.Forecast

