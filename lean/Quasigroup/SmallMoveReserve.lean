import Quasigroup.SmallMovePrices
import Quasigroup.PrimeCutsUniform

/-! A uniform reserve for the first domain. It uses the same rounded rank, exponent margin and threshold window as the position problem. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.SmallMove
open Submodule Module Clifford
universe u v w t
open Tensor Tensor.Problem Tensor.Problem.NaturalAction CyclicScan Subgroup
  Cut Moving
variable {p : ℕ} 
  {m l c d : ℕ}
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 720000

open PrimeCuts
variable {A L a z : ℕ}

open Filter
variable {ε : ℝ} {C n : ℕ}

structure Room (c L d z : ℕ) : Prop where
  first : Parameters c d z L 1
  twice : Parameters c d z (2*L) 1
  cube : 4*L^2*z^3 ≤ d

theorem window (w : Window d) (lp : 0 < L) (zp : 0 < z)
    (cc : c ≤ capAt d) (ll : 2*L ≤ capAt d) (zz : z ≤ capAt d) : Room c L d z := by
  have b := w.base
  refine ⟨(w.use (L := L) (by omega) (by omega) zz (Nat.zero_le _) cc lp (by decide) zp).1,
    (w.use ll (by omega) zz (Nat.zero_le _) cc (by omega) (by decide) zp).1,?_⟩
  have dp : 1 ≤ (d:ℝ) := by exact_mod_cast w.positive
  have s : capAt d^68 ≤ d := by
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_pow]
    exact (w.power.trans (Real.rpow_le_rpow_of_exponent_le dp
      (show FlagRun.σ ≤ 1 by norm_num [FlagRun.σ]))).trans_eq (Real.rpow_one _)
  calc
    4*L^2*z^3 = (2*L)^2*z^3 := by ring
    _ ≤ capAt d^2*capAt d^3 := Nat.mul_le_mul (Nat.pow_le_pow_left ll _) (Nat.pow_le_pow_left zz _)
    _ ≤ capAt d^68 := by rw [←pow_add]; exact Nat.pow_le_pow_right (by omega) (by decide)
    _ ≤ d := s

theorem eventually_room (c L : ℕ) (lp : 0 < L) (ep : 0 < ε) (sm : ε < margin C) :
    ∀ᶠ n : ℕ in atTop, Room c L (costLog n) (tableZ n ε) ∧
      ((2*L*costLog n^2/tableZ n ε:ℕ):ℝ) ≤
      16*(L:ℝ)*(Real.logb 2 n)^((2:ℝ)-ε) := by
  have e := sm.le.trans (narrow C)
  have u := ((tendsto_rpow_atTop (show 0 < τ by norm_num [τ])).comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp dimensions_tend))
  filter_upwards [uniform 1 C c L lp ep sm,dimensions_tend.eventually windows,
    u.eventually (eventually_ge_atTop (↑(max (2*L) c):ℝ))] with n b w q
  have a : max (2*L) c ≤ capAt (costLog n) := Nat.le_floor q
  have big : 0 < n := lt_of_lt_of_le (by decide) b.ready.lowerN
  have z : tableZ n ε ≤ capAt (costLog n) :=
    (integer_scale big ep).trans (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast (show 1 ≤ costLog n from Nat.succ_pos _)) e))
  exact ⟨window w lp b.ready.largeZ.pos (by omega) (by omega) z,b.exponent_bound⟩

end QIso.SmallMove

