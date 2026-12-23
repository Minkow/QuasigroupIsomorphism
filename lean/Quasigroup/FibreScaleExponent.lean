import Quasigroup.FibreScaleWindow

/-! Pay for a growing power of n by increasing the inner saving. The outer exponent is unchanged. Both floors are retained. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreScale
open Short Schreier Glue Factors KnownBoard Clifford PrimeCuts FibreLink
universe u
variable {n c k : ℕ} {ε : ℝ}
set_option maxHeartbeats 3600000
set_option synthInstance.maxSize 19000
set_option synthInstance.maxHeartbeats 360000
variable (w : Ready n c ε)
include w

theorem higher : Real.logb 2 n ≤ Real.logb 2 (enlarge n ε) :=
  Real.logb_le_logb_of_le (by norm_num)
    (Nat.cast_pos.mpr (by have := w.core.big; omega)) (by exact_mod_cast expands w.toReady)

theorem higher_floor : tableZ n ε ^ 16 ≤ tableZ (enlarge n ε) (tune ε) := by
  let D := Real.logb 2 n
  have h : 1 ≤ D := Entropy.Window.lg_ge w.core.big
  have p : 0 < D := by linarith
  have f : (tableZ n ε:ℝ) ≤ D^ε := Nat.floor_le (by positivity)
  apply Nat.le_floor
  rw [Nat.cast_pow]
  refine (pow_le_pow_left₀ (by positivity) f 16).trans ?_
  rw [←Real.rpow_mul_natCast p.le,Nat.cast_ofNat]
  exact Real.rpow_le_rpow p.le (higher w) w.lifted.core.positive.le

theorem twice :
    2 * KnownBoard.exponent (enlarge n ε) (tune ε) ≤ KnownBoard.exponent n ε := by
  let D := Real.logb 2 n
  have h : 1 ≤ D := Entropy.Window.lg_ge w.core.big
  have p : 0 < D := by linarith
  have f : (tableZ n ε:ℝ) ≤ D^ε := Nat.floor_le (by positivity)
  have q : Real.logb 2 (enlarge n ε) ≤ D^(ε*7+1) := by
    rw [log_eq,Real.rpow_add p,Real.rpow_one]
    refine mul_le_mul_of_nonneg_right ?_ p.le
    simpa only [←Real.rpow_mul_natCast p.le,Nat.cast_ofNat] using
      pow_le_pow_left₀ (by positivity) f 7
  have s : tune ε ≤ 2 := (w.lifted.small.le.trans (narrow 1)).trans (by norm_num [τ])
  have a : 0 ≤ Real.logb 2 (enlarge n ε) := p.le.trans (higher w)
  unfold KnownBoard.exponent
  have t : 2 ≤ D^ε := (show (2:ℝ) ≤ tableZ n ε by linarith [w.core.large]).trans f
  refine (mul_le_mul t (Real.rpow_le_rpow a q (sub_nonneg.mpr s))
    (Real.rpow_nonneg a _) (by positivity)).trans ?_
  rw [←Real.rpow_mul p.le,←Real.rpow_add p]
  apply Real.rpow_le_rpow_of_exponent_le h
  unfold tune
  nlinarith [w.core.positive]

theorem exponent :
    KnownBoard.exponent (enlarge n ε) (tune ε) ≤ KnownBoard.exponent n ε :=
  (le_mul_of_one_le_left (by linarith [exponent_ge w.lifted.core.toWindow])
    (by norm_num : (1:ℝ) ≤ 2)).trans (twice w)

end QIso.FibreScale

