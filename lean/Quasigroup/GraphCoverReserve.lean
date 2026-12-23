import Quasigroup.GraphCoverParameters

/-! Keep the paper's stronger density bound at every shortened prefix, with an explicit extra bit for adding the missed and oversized terms. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.GraphCover
open Finset Filter Fourier Energy Forecast
open Cluster.Paper Numbering.Paper
universe u v w i j t
variable {T W d p n k a b l r : ℕ} {η ζ : ℝ}

def retained (d : ℕ) := ⌈(d:ℝ)^(0.0007:ℝ)⌉₊
def Reserve (d : ℕ) := 1 ≤ retained d ∧ budget d + (retained d+1) ≤ finalBits d ∧
    finalBits d ≤ cube d

theorem reserve : ∀ᶠ d : ℕ in atTop, Reserve d := by
  filter_upwards [eventually_ge_atTop 1,
    compare (by norm_num : (0.0007:ℝ) < 0.0008) (by norm_num) 3] with d hd u
  have a : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have v : 1 ≤ retained d := by
    apply Nat.cast_le (α := ℝ) |>.mp
    rw [Nat.cast_one]
    exact (Real.one_le_rpow a (by norm_num)).trans (Nat.le_ceil _)
  have b : budget d ≤ retained d :=
    Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le a (by norm_num))
  have m : 3*retained d ≤ finalBits d := u.trans slacken
  exact ⟨v,by omega,Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le a (by norm_num))⟩

theorem halves (u : ℕ) : dyadic (u+1) + dyadic (u+1) = dyadic u := by
  rw [← two_mul,combine,show dyadic 1 = 1/2 by norm_num [dyadic]]
  ring

variable (h : Costs T d η) (w : W ≤ T) (v : Reserve d) (y : l ≤ T)

include h w v y

theorem remains {δ : ℝ} (z : δ ≤ dyadic (finalBits d)) :
    (cut W T:ℝ)^l * (δ+l*rho d) ≤ dyadic (retained d) := by
  have u : (cut W T)^l ≤ 2^budget d := by
    rw [cut_eq,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) ((Nat.mul_le_mul_left _ y).trans (loss h w))
  have b : l ≤ budget d := y.trans (powers h.window).1
  have c : (cut W T)^l*l ≤ 2^(budget d+budget d) := by
    rw [pow_add]
    exact Nat.mul_le_mul u (b.trans Nat.lt_two_pow_self.le)
  have k : budget d+budget d+(retained d+1) ≤ sparsity d := by
    obtain ⟨_,a,f⟩ := v
    have j := h.window.cost
    omega
  rw [mul_add,← mul_assoc _ _ (rho d),← Nat.cast_pow,← Nat.cast_mul]
  refine le_trans (add_le_add
    ((mul_le_mul_of_nonneg_left z (Nat.cast_nonneg _)).trans (scale_nat u v.2.1))
    (scale_nat c k)) (halves _).le

end QIso.GraphCover

