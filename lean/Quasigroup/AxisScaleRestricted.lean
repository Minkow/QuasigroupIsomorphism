import Quasigroup.AxisScaleHeight
import Quasigroup.FibreScaleInitial

/-! The visible generators need only one lift each. Every generated subcover has the original logarithmic order bound with additive coefficient k. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisScale
open Clifford PrimeCuts
universe u
variable {d z n c k : ℕ} {ε : ℝ}
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 18200
set_option synthInstance.maxHeartbeats 307000

open Carry Factors KnownBoard FibreScale
variable (w : FibreScale.Ready n c ε) (top : k ≤ tableZ n ε^6)
    {G O : Type u} [Group G] [Group O] [Finite G] [Finite O] {l : List Axis.{u}}
    (p : WideBoard.Model O l n c ε) (π : G →* O)
    (q : Bound π n k 0)

include w top q in
theorem restricted (D : Cover G (space l).T) (h : D.joint ≤ (p.cover.pull π).joint) :
    Nat.card D.joint ≤ 2^(tableZ n ε^8*costLog n^2) := by
  have s : Factors.bits π.ker ≤ (k:ℝ)*(costLog n:ℝ)^2 := by
    simpa only [Nat.cast_zero,zero_mul,add_zero] using q.size
  have u : Factors.bits p.cover.joint ≤ (6:ℝ)*(costLog n:ℝ)^2 := by
    have a := log_upper w.core.big
    have b : (1:ℝ) ≤ costLog n := by exact_mod_cast (show 1 ≤ costLog n from Nat.succ_pos _)
    have c := pow_le_pow_left₀ (Geometry.logCount_nonneg n) a 2
    exact p.size.trans (by nlinarith)
  have cap : k + 6 ≤ tableZ n ε ^ 8 := (le_trans (by omega) (stretch w top)).trans
    (Nat.pow_le_pow_right (window w).positive (by decide))
  have v : (k:ℝ)+6 ≤ (tableZ n ε:ℝ)^8 := by exact_mod_cast cap
  apply of_log Nat.card_pos
  refine (smaller (p.cover.pull π) D h).1.trans ((pull_size p.cover π).trans
    ((add_le_add s u).trans ?_))
  rw [←add_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow]
  exact mul_le_mul_of_nonneg_right v (sq_nonneg _)

end QIso.AxisScale

