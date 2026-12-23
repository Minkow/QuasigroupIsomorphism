import Quasigroup.ForecastScale

/-! One finite numerical test controls both separation of global predictions and erasure of nonprimitive sample positions in a local correction test. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Distance
open Finset
universe u v w i j t
variable {X : Type u} [AddCommGroup X] {R : Type v} [CommRing R]
  {a b m n p k : ℕ} {f g : X → R}
variable {Z : Type w} {l r d T : ℕ} {P Q : X → Z}
open Forecast Filter

def rows (T k : ℕ) := T*(4*k+1)+1

def Enough (T d : ℕ) := T * rows T (budget d + 1) + 1 < finalBits d

theorem enough : ∀ᶠ d : ℕ in atTop, ∀ T : ℕ, (T:ℝ) ≤ (d:ℝ)^(0.000001:ℝ) →
    Enough T d := by
  filter_upwards [eventually_ge_atTop 1,
    Cluster.Paper.limit (by norm_num : (0.000042:ℝ) < 0.0008) 15] with d hd h
  intro T u
  have y : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have a := Real.one_le_rpow y (by norm_num : (0:ℝ) ≤ 0.00004)
  have z : 4*((budget d : ℝ)+1)+1 ≤ 13*(d:ℝ)^(0.00004:ℝ) := by
    unfold budget
    linarith [Nat.ceil_lt_add_one (show 0 ≤ (d:ℝ)^(0.00004:ℝ) by positivity)]
  have c : (T:ℝ)*(4*((budget d : ℝ)+1)+1)+1 ≤ 14*(d:ℝ)^(0.000041:ℝ) := by
    have b := mul_le_mul u z (by positivity) (by positivity)
    rw [mul_left_comm _ (13:ℝ),← Real.rpow_add (by positivity)] at b
    norm_num at b
    linarith [Real.one_le_rpow y (by norm_num : (0:ℝ) ≤ 0.000041)]
  have j := mul_le_mul u c (by positivity) (by positivity)
  rw [mul_left_comm _ (14:ℝ),← Real.rpow_add (by positivity)] at j
  unfold Enough rows
  apply Nat.cast_lt (α := ℝ) |>.mp
  push_cast
  refine lt_of_lt_of_le ?_ (Nat.le_ceil _)
  norm_num at j
  linarith [Real.one_le_rpow y (by norm_num : (0:ℝ) ≤ 0.000042)]

end QIso.Distance

