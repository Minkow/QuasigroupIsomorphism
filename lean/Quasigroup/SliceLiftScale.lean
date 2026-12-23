import Quasigroup.PrimeCutsWindow
import Quasigroup.PrimeCutsScale

/-! A consequence of the existing window, with all numerical parameters allowed to grow. -/
noncomputable section
set_option autoImplicit false
namespace QIso.SliceLift
open Planes.PlanarSL Matrix
universe u v w
variable {K : Type v} [Field K] {p m r l : ℕ} [Fact p.Prime]
set_option maxHeartbeats 800000
open PrimeCuts
theorem enough {d A z : ℕ} (w : Window d) (aa : A ≤ capAt d) (zz : z ≤ capAt d)
    (ap : 0 < A) : 256*(allowance A z + 1)^3 < A*d^2 := by
  have dp : 1 ≤ (d:ℝ) := by exact_mod_cast w.positive
  have s : capAt d^68 ≤ d := by
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_pow]
    exact (w.power.trans (Real.rpow_le_rpow_of_exponent_le dp
      (show FlagRun.σ ≤ 1 by norm_num [FlagRun.σ]))).trans_eq (Real.rpow_one _)
  have b : 256 < capAt d ^ 2 := lt_of_lt_of_le (by decide : 256 < 43^2)
    (Nat.pow_le_pow_left w.base 2)
  have t := w.base
  calc
    _ ≤ 256*(capAt d^6)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (allowance_scale w.base aa zz) _)
    _ < capAt d^2*(capAt d^6)^3 :=
      Nat.mul_lt_mul_of_pos_right b (Nat.pow_pos (Nat.pow_pos (by omega)))
    _ ≤ capAt d^68 := by
      rw [←pow_mul,←pow_add]
      exact Nat.pow_le_pow_right (by omega) (by decide)
    _ ≤ d := s
    _ ≤ d^2 := Nat.le_self_pow (by decide) _
    _ ≤ A*d^2 := Nat.le_mul_of_pos_left _ ap

end QIso.SliceLift

