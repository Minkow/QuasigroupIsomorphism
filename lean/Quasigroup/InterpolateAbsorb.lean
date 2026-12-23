import Quasigroup.InterpolateParameters

/-! Uniform absorption of an arbitrary fixed polynomial in the integer bound. -/
noncomputable section
set_option autoImplicit false
namespace QIso.Interpolate
open Finset Sampler
universe u v w t
open Filter
namespace Paper

theorem exponent (k : ℕ) :
    ∀ᶠ d : ℝ in atTop, ((28*dim d*scale d*k : ℕ) : ℝ) ≤ d^(1.1:ℝ) := by
  filter_upwards [(tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.059999)).eventually
    (eventually_ge_atTop (84*(k:ℝ))),eventually_ge_atTop 1] with d slack hd
  have pos : 0 < d := by linarith
  have u := dim_bound hd
  have v : (scale d : ℝ) ≤ d^(0.04:ℝ) := Nat.floor_le (by positivity)
  push_cast
  calc
    _ ≤ 28*(3*d^(1.000001:ℝ))*d^(0.04:ℝ)*k := by gcongr
    _ = (84*(k:ℝ))*(d^(1.000001:ℝ)*d^(0.04:ℝ)) := by ring
    _ ≤ d^(0.059999:ℝ)*(d^(1.000001:ℝ)*d^(0.04:ℝ)) :=
      mul_le_mul_of_nonneg_right slack (by positivity)
    _ = _ := by rw [← Real.rpow_add pos,← Real.rpow_add pos]; norm_num

theorem slack (k : ℕ) :
    ∀ᶠ d : ℝ in atTop, ∀ q : ℕ, q ≤ 2^(28*dim d*scale d) →
      ((q:ℝ)^k ≤ 2^(d^(1.1:ℝ))) := by
  filter_upwards [exponent k] with d h
  intro q u
  have v := Nat.pow_le_pow_left u k
  rw [← pow_mul] at v
  have w := (Nat.cast_le (α := ℝ)).mpr v
  push_cast at w
  apply w.trans
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h

theorem sizes : ∀ᶠ d : ℝ in atTop, ∀ m n b w : ℕ, 0 < m →
    (m:ℝ) ≤ 2^(d^(1.000001:ℝ)) → (n:ℝ) ≤ 2^(d^(1.000001:ℝ)) →
    b ≤ reciprocal d → w ≤ reciprocal d → Size m n b w (dim d) (scale d) := by
  filter_upwards [scale_bound,eventually_ge_atTop 1] with d h hd
  intro m n b w hm u v a c
  refine ⟨positive _,Nat.floor_pos.mpr (Real.one_le_rpow hd (by norm_num)),sufficient d hm u,
    ?_,h,a,c⟩
  by_cases hn : 0 < n
  · exact (ceiling n).le.trans (Nat.pow_le_pow_right (by decide) (sufficient d hn v))
  exact (Nat.eq_zero_of_not_pos hn).le.trans (Nat.zero_le _)

end Paper
end QIso.Interpolate

