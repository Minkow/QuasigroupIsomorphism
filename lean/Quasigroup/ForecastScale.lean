import Quasigroup.AssemblyAdvance
import Quasigroup.ClusterPipeline
import Quasigroup.PlotForecast

/-! Integer thresholds for the Fourier argument. Rounding all requested accuracies upwards gives slightly stronger, dyadic error bounds. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Forecast
open Finset Filter Fourier
open Cluster.Paper Numbering.Paper
universe u v w s t i j
variable {T d r k g u q m l e N : ℕ}

def budget (d : ℕ) := ⌈(d:ℝ)^(0.00004:ℝ)⌉₊
def sideLen (d : ℕ) := ⌊(d:ℝ)^(0.001:ℝ)⌋₊
def cube (d : ℕ) := ⌈(d:ℝ)^(0.006:ℝ)⌉₊
def single (d : ℕ) := ⌈(d:ℝ)^(0.002:ℝ)⌉₊
def finalBits (d : ℕ) := ⌈(d:ℝ)^(0.0008:ℝ)⌉₊
def limitArity (d : ℕ) := ⌊(d:ℝ)^(0.02:ℝ)⌋₊

def dyadic (k : ℕ) := ((2:ℝ)^k)⁻¹
def threshold (d : ℕ) := 2^sparsity d

theorem dyadic_pos (k : ℕ) : 0 < dyadic k := by unfold dyadic; positivity
theorem base (d : ℕ) : 0 < threshold d := by unfold threshold; positivity

theorem compare {a b : ℝ} (h : a < b) (na : 0 ≤ a) (c : ℕ) :
    ∀ᶠ d : ℕ in atTop, c*⌈(d:ℝ)^a⌉₊ ≤ ⌊(d:ℝ)^b⌋₊ := by
  filter_upwards [eventually_ge_atTop 1, Cluster.Paper.limit h (2*c)] with d hd y
  have z : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have f := Real.one_le_rpow z na
  apply Nat.le_floor
  push_cast
  have v : (⌈(d:ℝ)^a⌉₊:ℝ) ≤ 2*(d:ℝ)^a := by
    linarith [Nat.ceil_lt_add_one (show (0:ℝ) ≤ (d:ℝ)^a by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left v (Nat.cast_nonneg (α := ℝ) c)]

theorem slacken {x : ℝ} : ⌊x⌋₊ ≤ ⌈x⌉₊ := Nat.floor_le_ceil _

end QIso.Forecast

