import Quasigroup.ScoreWeight
import Quasigroup.ScoreTest
import Quasigroup.QuadCutoff

/-! The signed integer score equals the full sum of squared correlations times the square of the sample size. No complex number is used in the executable test. -/
noncomputable section
set_option autoImplicit false
namespace QIso.Fourier.Score
open Finset
universe u v w t
variable {n : ℕ} [NeZero n]
open Shifts
open scoped ComplexConjugate
variable {X : Type u} [Fintype X] (g : X → ℤ) (q : X → ZMod n)
open Predictor

def wave (g : X → ℤ) (q : X → ZMod n) (u : ZMod n) (x : X) :=
  (g x:ℂ)*conj (primitive n (u*q x))

def score := ∑ u ∈ units n, ‖mean (wave g q u)‖^2

omit [Fintype X] in
theorem single (x y : X) :
    ∑ u ∈ units n, wave g q u x * conj (wave g q u y) =
    ((g x * g y * weight (q y-q x):ℤ) : ℂ) := by
  rw [Int.cast_mul,Int.cast_mul,identity,mul_sum]
  refine sum_congr rfl fun u _ => ?_
  simp only [wave,map_mul,starRingEnd_self_apply,mul_sub,char_sub,map_intCast]
  ring

omit [NeZero n] in
theorem interchange (s : Finset (ZMod n)) (F : X → ZMod n → ℂ) :
    ∑ u ∈ s, mean (fun x => F x u) = mean (fun x => ∑ u ∈ s, F x u) := by
  simp only [mean,← sum_div]
  rw [sum_comm]

theorem exact_score : score g q = (raw g q:ℝ)/(Fintype.card X:ℝ)^2 := by
  apply Complex.ofReal_injective
  rw [score,Complex.ofReal_sum]
  simp only [mean_square]
  rw [interchange]
  simp_rw [interchange,single]
  rw [Complex.ofReal_div,Complex.ofReal_intCast,Complex.ofReal_pow,Complex.ofReal_natCast]
  simp only [raw,mean,← sum_div,Int.cast_sum]
  rw [div_div,pow_two]

end QIso.Fourier.Score

