import Quasigroup.ForecastPowers

/-! One range of input parameters for all spectral projections. The proof is uniform in the growing type count and in the transported lists. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Forecast
open Finset Filter Fourier
open Cluster.Paper Numbering.Paper
universe u v w s t i j
variable {T d r k g u q m l e N : ℕ}

structure Window (T d : ℕ) : Prop where
  types : 2 ≤ T
  names : prefixBits T ≤ budget d
  side : budget d < sideLen d
  arity : 3*sideLen d^2 ≤ limitArity d
  digits : budget d + finalBits d ≤ single d
  telescope : (single d+1)*sideLen d^3 ≤ cube d
  cost : 5+2*budget d+8*cube d ≤ sparsity d
  density : 4*sparsity d ≤ densityBits d
  rank : 8*sparsity d ≤ rankCut d

theorem window :
    ∀ᶠ d : ℕ in atTop, ∀ T : ℕ, 2 ≤ T → (T:ℝ) ≤ (d:ℝ)^(0.000001:ℝ) → Window T d := by
  filter_upwards [prefix_limit,volume_limit,
    compare (by norm_num : (0.00004:ℝ) < 0.001) (by norm_num) 2,
    compare (by norm_num : (0.0008:ℝ) < 0.002) (by norm_num) 2,
    compare (by norm_num : (0.006:ℝ) < 0.01) (by norm_num) 16,
    compare (by norm_num : (0.01:ℝ) < 0.04) (by norm_num) 4,
    compare (by norm_num : (0.01:ℝ) < 0.52) (by norm_num) 8,
    eventually_ge_atTop 1] with d hp v a b c j r hd
  intro T t w
  have n : prefixBits T ≤ budget d := Nat.cast_le (α := ℝ) |>.mp ((hp T w).trans (Nat.le_ceil _))
  have y := (prefix_estimate t).2.1.trans n
  have p : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have u : budget d ≤ finalBits d :=
    Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le p (by norm_num))
  have f : budget d ≤ cube d :=
    Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le p (by norm_num))
  change 2*budget d ≤ sideLen d at a
  have q : 2*finalBits d ≤ single d := b.trans slacken
  change 16*cube d ≤ sparsity d at c
  exact ⟨t,n,by omega,v.2,by omega,v.1,by omega,
    (Nat.mul_le_mul_left _ slacken).trans j,
    (Nat.mul_le_mul_left _ slacken).trans (r.trans slacken)⟩

end QIso.Forecast

