import Quasigroup.KnownBoardApply
import Quasigroup.KnownBoardGrowth
import Quasigroup.RecordTheorem

/-! For a large family the terminal orbit list grows with z. Its degree uses the linear envelope. Group order and matrix volume retain their original parameters. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.NameBoard
open Equiv Short Schreier Glue Carry KnownBoard Clifford PrimeCuts Tensor.Problem Shifts
universe u v w t
variable {G : Type u} [Group G] {n c : ℕ} {ε : ℝ}
set_option maxHeartbeats 4600000
set_option synthInstance.maxSize 17500
set_option synthInstance.maxHeartbeats 350000

open Filter

def cut (n : ℕ) (ε : ℝ) := 2100 * tableZ n ε
def width (n : ℕ) (ε : ℝ) := 6 + cut n ε
def limit (n : ℕ) (ε : ℝ) := 2^(width n ε * costLog n)

structure Ready (n c : ℕ) (ε : ℝ) : Prop where
  core : KnownBoard.Room n c ε
  small : ε < margin 1
  setup : RootScan.Setup 5000 1 c 2 n ε
  enough : AxisPlan.Fits 5000 1 n ε

theorem eventually_ready (c : ℕ) (pos : 0 < ε) (small : ε < margin 1) :
    ∀ᶠ n : ℕ in atTop, Ready n c ε := by
  have a : ε < margin 0 := small.trans (by norm_num [margin,τ])
  filter_upwards [KnownBoard.eventually_room c pos a,
    RootScan.eventually_setup 5000 1 c 2 (by decide) pos small,
    AxisPlan.eventually_fits 5000 1 pos small] with n h r u
  exact ⟨h,small,r,u⟩

namespace Ready
variable (w : Ready n c ε)
include w

theorem many : 16 ≤ tableZ n ε := by exact_mod_cast w.core.large

theorem spread : 6 * tableZ n ε ≤ costLog n := by
  have f : tableZ n ε ^ 15 ≤ costLog n := by
    exact_mod_cast w.core.ready.fit.trans (log_upper w.core.big)
  have a : tableZ n ε ^ 2 ≤ tableZ n ε ^ 15 :=
    Nat.pow_le_pow_right (by have := w.many; omega) (by decide)
  exact le_trans (by nlinarith [w.many]) (a.trans f)

theorem fits :
    scale 2 (width n ε) ≤ envelope 5000 1 (tableZ n ε) (costLog n) := by
  have a : 5000 * tableZ n ε ≤ 5000 * tableZ n ε * costLog (costLog n) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  simp only [scale,width,cut,envelope,pow_one]
  have := w.many
  omega

theorem group_fits : 6+2^2 ≤ envelope 5000 1 (tableZ n ε) (costLog n) := by
  apply le_trans _ w.fits
  simp [scale,width]

end Ready

end QIso.NameBoard

