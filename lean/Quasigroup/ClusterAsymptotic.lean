import Quasigroup.ClusterScan
import Quasigroup.InterpolateParameters

/-! Uniformly validate the actual floors, with type count varying at every order. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Cluster
open Finset
universe u v w t s i j
namespace Paper

open Filter
def rows (d : ℕ) := ⌊(d:ℝ)^(0.125:ℝ)⌋₊
def densityBits (d : ℕ) := ⌊(d:ℝ)^(0.04:ℝ)⌋₊
def radius (d : ℕ) := ⌈(d:ℝ)^(0.5:ℝ)⌉₊

theorem eighth {d : ℕ} (pos : 0 < d) : (rows d)^8 ≤ d := by
  have h : (0:ℝ) < d := Nat.cast_pos.mpr pos
  have z : (rows d : ℝ)^8 ≤ (d : ℝ) := calc
    _ ≤ ((d:ℝ)^(0.125:ℝ))^8 :=
      pow_le_pow_left₀ (by positivity) (Nat.floor_le (by positivity)) _
    _ = _ := by rw [← Real.rpow_mul_natCast h.le]; norm_num
  exact_mod_cast z

theorem limits : ∀ᶠ d : ℕ in atTop, ∀ T : ℕ, 2 ≤ T →
    (T:ℝ) ≤ (d:ℝ)^(0.000001:ℝ) → Range T (rows d) (densityBits d) d := by
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.124989) |>.comp
      tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 32),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.085) |>.comp
      tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 2)] with d hd factor margin
  have hp : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  intro T hT size
  refine ⟨hT,?_,?_,eighth hd⟩
  · apply Nat.le_floor
    push_cast
    calc
      _ ≤ (d:ℝ)^(0.124989:ℝ) * ((d:ℝ)^(0.000001:ℝ))^11 :=
        mul_le_mul factor (pow_le_pow_left₀ (by positivity) size 11) (by positivity) (by positivity)
      _ = _ := by rw [← Real.rpow_mul_natCast hp.le,← Real.rpow_add hp]; norm_num
  apply Nat.le_floor
  push_cast
  calc
    _ ≤ (d:ℝ)^(0.085:ℝ)*(d:ℝ)^(0.04:ℝ) :=
      mul_le_mul margin (Nat.floor_le (by positivity)) (by positivity) (by positivity)
    _ = _ := by rw [← Real.rpow_add hp]; norm_num

theorem fourth {d : ℕ} (pos : 0 < d) : ((rows d:ℝ)^4) ≤ (d:ℝ)^(0.5:ℝ) := calc
  _ ≤ ((d:ℝ)^(0.125:ℝ))^4 :=
    pow_le_pow_left₀ (by positivity) (Nat.floor_le (by positivity)) _
  _ = _ := by rw [← Real.rpow_mul_natCast (Nat.cast_pos.mpr pos).le]; norm_num

theorem room {d T : ℕ} (h : Range T (rows d) (densityBits d) d) :
    width T * rows d ≤ radius d := by
  have a := h.long_enough
  have b : 0 < d := (Nat.pow_pos (by omega : 0 < rows d)).trans_le h.top
  apply h.room.trans
  have f := Nat.pow_le_pow_right (show 0 < rows d by omega) (by decide : 2 ≤ 4)
  apply f.trans
  have z : (rows d:ℝ)^4 ≤ (radius d:ℝ) := (fourth b).trans (Nat.le_ceil _)
  exact_mod_cast z

end Paper
end QIso.Cluster

