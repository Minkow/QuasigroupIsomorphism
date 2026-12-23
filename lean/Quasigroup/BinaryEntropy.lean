import Quasigroup.Distribution
import Mathlib.Analysis.Complex.ExponentialBounds

/-! A binary entropy bound at the threshold 1/64. The off-centre
probability of a difference is bounded, not evaluated as if two
nonzero inputs could never cancel. -/
noncomputable section
set_option autoImplicit false
open Finset
open scoped Classical
namespace QIso.Entropy

def binary (u : ℝ) := (Real.negMulLog u + Real.negMulLog (1-u))/Real.log 2

theorem small_atom {u : ℝ} (hu : u < 1) : Real.negMulLog (1-u) ≤ u := by
  have ha : 0 < 1-u := by linarith
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr ha)
  rw [Real.log_inv] at h
  have hm := mul_le_mul_of_nonneg_left h ha.le
  rw [mul_sub,mul_inv_cancel₀ ha.ne'] at hm
  rw [Real.negMulLog_def]
  linarith

theorem binary_growth {u s : ℝ} (hu : 0 ≤ u) (small : u ≤ 1/64)
    (hmin : 2*u*(1-u) ≤ s) (hmax : s ≤ 2*u) :
    (5/4)*binary u ≤ binary s := by
  rcases hu.eq_or_lt with e | e
  · subst u
    have : s = 0 := by linarith
    simp [this,binary]
  have ha : (15/8)*u ≤ s := by nlinarith [mul_le_mul_of_nonneg_left small e.le]
  have hs : 0 < s := by linarith
  have h1 : 6 * Real.log 2 ≤ - Real.log u := by
    have h := Real.log_le_log e (show u ≤ ((2:ℝ)^6)⁻¹ from by norm_num; linarith)
    rw [Real.log_inv,Real.log_pow] at h
    norm_num at h
    linarith
  have h2 := Real.log_le_log hs hmax
  rw [Real.log_mul (by norm_num) e.ne'] at h2
  have h3 : (15/8)*u*(-Real.log u-Real.log 2) ≤ s*(-Real.log s) :=
    mul_le_mul ha (by linarith) (by linarith [Real.log_two_gt_d9]) hs.le
  have h4 := small_atom (u := u) (by linarith)
  have h5 := Real.negMulLog_nonneg (x := 1-s) (by linarith) (by linarith)
  have h6 : 2/3 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  unfold binary
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Real.log_pos (by norm_num)).le
  unfold Real.negMulLog at h4 h5 ⊢
  linarith [mul_le_mul_of_nonneg_left h1 hu,mul_le_mul_of_nonneg_left h6 hu]

namespace Law
variable {Ω A : Type*} [Fintype Ω] (μ : Law Ω)

def hit (X : Ω → A) (a : A) (w : Ω) : Bool := decide (a = X w)
def indicator (X : Ω → A) (a : A) (w : Ω) : ℝ := if a = X w then 1 else 0

theorem indicator_avg (X : Ω → A) (a : A) : μ.avg (indicator X a) = μ.dist X a := rfl

theorem dist_le_one (X : Ω → A) (a : A) : μ.dist X a ≤ 1 :=
  μ.avg_bound fun x => by split <;> norm_num

theorem hit_true (X : Ω → A) (a : A) : μ.dist (hit X a) true = μ.dist X a := by
  simp [dist,hit]

theorem hit_false (X : Ω → A) (a : A) : μ.dist (hit X a) false = 1 - μ.dist X a := by
  have h := μ.dist_sum (hit X a)
  rw [Fintype.sum_bool,hit_true] at h
  linarith

theorem hit_entropy (X : Ω → A) (a : A) :
    μ.ent (hit X a) = binary (1 - μ.dist X a) := by
  rw [distribution_entropy, shannon, Fintype.sum_bool, hit_true,hit_false,binary]
  ring_nf

theorem split_atom (X : Ω → A) (a : A) :
    μ.ent X = binary (1 - μ.dist X a) + μ.cond X (hit X a) := by
  have h : Determines X (hit X a) := fun x y e => by simp [hit,e]
  rw [cond, redundant _ h,hit_entropy]
  ring

end Law
end QIso.Entropy
