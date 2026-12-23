import Quasigroup.AxisReturnBases
import Quasigroup.AxisReturnReserve
import Quasigroup.WideBoardSift

/-! Charge the cached generator lifts and the defect test on the matrix kernel. Both refer to the same prepared presentation. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisReturn
open Clifford PrimeCuts AxisScale
universe u
variable {d z n c k : ℕ} {ε : ℝ}
set_option maxHeartbeats 5900000
set_option synthInstance.maxSize 24700
set_option synthInstance.maxHeartbeats 494000

variable (w : FibreScale.Ready n c ε)

open Carry KnownBoard FibreAction Short FlagScan
variable {G : Type u} [Group G] [Finite G] {l : List Axis.{u}}
    (u : Supply G l (FibreScale.enlarge n ε) c (FibreScale.tune ε))
    (law : Laws.{u} c)
    (A : FibreAction.Board G) (based : A.Based)
    (deg : A.degree ≤ FibreScale.enlarge n ε)
    (room : Carry.volume l ≤ 2 * Real.logb 2 n)
    (order : Nat.card u.cover.joint ≤ 2^(tableZ n ε ^ 8 * costLog n ^ 2))

def opening (extra : ℕ) :=
  letI := A.action
  extra + NormalGate.bill u.cover A.labels.entries u.keys

include w law based deg room in
theorem opening_le (extra : ℕ)
    (paid : (extra:ℝ) ≤ ((6*costLog (FibreScale.enlarge n ε)^2:ℕ):ℝ)*
      fee (FibreScale.enlarge n ε) c (FibreScale.tune ε)) :
    (opening u A extra : ℝ) ≤ reserve n c ε := by
  letI := A.action
  have bound : Nat.card A.X ≤ FibreScale.enlarge n ε + (FibreScale.enlarge n ε)^2 :=
    deg.trans (Nat.le_add_right _ _)
  have upper := WideBoard.package u.cover law A.labels.entries (A.base based) u.generate
    w.lifted bound (room.trans (mul_le_mul_of_nonneg_left (FibreScale.higher w) (by norm_num)))
    u.mass ((alphabet_size A.labels).trans_le bound) (u.length w.lifted.core.big) extra paid
  refine upper.trans (le_trans ?_ (pre w))
  exact (le_add_of_nonneg_right (by unfold fee; positivity)).trans (AxisLift.invoice w.lifted.core)

end QIso.AxisReturn

