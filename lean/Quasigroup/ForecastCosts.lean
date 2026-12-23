import Quasigroup.ForecastConfig

/-! Uniform reserve for short phase words and all bad points at every persistent prefix. The reserve controls actual finite list sizes. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Forecast
open Finset Filter Fourier
open Cluster.Paper Numbering.Paper
universe u v w s t i j
variable {T d r k g u q m l e N : ℕ}
variable {η : ℝ}

structure Costs (T d : ℕ) (η : ℝ) : Prop extends Config T d η where
  words : 10*sparsity d^2 ≤ densityBits d
  twice : 2*densityBits d ≤ rankCut d
  lists : listCost T d ≤ rankCut d

theorem costs :
    ∀ᶠ d : ℕ in atTop, ∀ T : ℕ, 2 ≤ T → (T:ℝ) ≤ (d:ℝ)^(0.000001:ℝ) →
      ∀ η : ℝ, 1 ≤ η*T → Costs T d η := by
  filter_upwards [Forecast.uniform,Cluster.Paper.uniform 1,
    Cluster.Paper.limit (by norm_num : (0.02:ℝ) < 0.04) 10,
    compare (by norm_num : (0.04:ℝ) < 0.52) (by norm_num) 2] with d c u z e
  intro T t w η y
  refine ⟨c T t w η y,?_,(Nat.mul_le_mul_left 2 slacken).trans (e.trans slacken),?_⟩
  · apply Nat.le_floor
    push_cast
    refine le_trans ?_ z.le
    rw [show (0.02:ℝ)=0.01*(2:ℕ) by norm_num,Real.rpow_mul_natCast (by positivity)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) sparse_bound _)
      (by norm_num)
  exact (Nat.cast_le (α := ℝ)).mp ((u T w).1.le.trans (Nat.le_ceil _))

end QIso.Forecast

