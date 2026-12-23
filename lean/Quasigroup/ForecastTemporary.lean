import Quasigroup.ForecastIndependent

/-! Choose exactly W times the number of naming units. Counting their point images uses only natural powers, including the case of an empty candidate list. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Forecast
open Finset Filter Fourier
open Cluster.Paper Numbering.Paper
universe u v w s t i j
variable {T d r k g u q m l e N : ℕ}
variable {η : ℝ}
variable {W x c b : ℕ}

theorem integer_exit (w : 0 < W) (k : W ≤ T) (a : m^T < 2^d)
    (x : N ≤ 2^(d*l)) : N*m^(W*l) ≤ 2^(2*d*l) := by
  have v : m^W ≤ 2^d := by
    by_cases e : m = 0
    · rw [e,zero_pow w.ne']; exact Nat.zero_le _
    exact (Nat.pow_le_pow_right (Nat.pos_of_ne_zero e) k).trans a.le
  rw [pow_mul,show 2*d*l=d*l+d*l by ring,pow_add]
  exact Nat.mul_le_mul x ((Nat.pow_le_pow_left v l).trans_eq (pow_mul 2 d l).symm)

theorem charge (w : 1 ≤ η*W) (a : x ≤ 2^(2*d*l)) :
    (x:ℝ) ≤ (2:ℝ)^(2*η*d*(W*l:ℕ)) := by
  refine (show (x:ℝ) ≤ (2:ℝ)^(2*d*l) by exact_mod_cast a).trans ?_
  rw [← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  calc
    _ ≤ 2*(d:ℝ)*l*(η*W) := le_mul_of_one_le_right (by positivity) w
    _ = _ := by ring

theorem temp_length (w : 1 ≤ η*W) (k : 0 < W) (a : 1 ≤ l) (h : (l+1)*W^10 ≤ d) :
    1 ≤ W*l ∧ ((W*l:ℕ):ℝ) ≤ η*d := by
  have v : W*l*W ≤ d := by
    rw [show W*l*W=l*W^2 by ring]
    exact (Nat.mul_le_mul (Nat.le_succ _)
      (Nat.pow_le_pow_right k (by decide : 2 ≤ 10))).trans h
  refine ⟨Nat.mul_pos k a,?_⟩
  apply le_of_mul_le_mul_right _ (Nat.cast_pos (α := ℝ) |>.mpr k)
  calc
    _ ≤ (d:ℝ) := by exact_mod_cast v
    _ ≤ (d:ℝ)*(η*W) := le_mul_of_one_le_right (by positivity) w
    _ = _ := by ring

theorem persistent (h : Window T d) (y : 1 ≤ d) : prefixBits T ≤ d := by
  have v : 1 ≤ (d:ℝ) := by exact_mod_cast y
  have u : densityBits d ≤ d := by
    apply Nat.floor_le_of_le
    exact (Real.rpow_le_rpow_of_exponent_le v
      (by norm_num : (0.04:ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
  have a := (powers h).2.1
  have b := h.density
  have c := h.names
  omega

end QIso.Forecast

