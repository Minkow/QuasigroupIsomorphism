import Quasigroup.AxisReturnStartup
import Quasigroup.AxisReturnReads
import Quasigroup.AxisReturnPayment

/-! Use a single prepared presentation for the gate, the new quotient scan and all subsequent calls. The projector receives the restored state and the corresponding integer count. -/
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

variable {S : Set G} (r : Counted S
    (AxisScale.limit n (KnownBoard.subgroup u.cover law).index ε) (unitCost n ε))
    (extra : ℕ)
    (paid : (extra:ℝ) ≤ ((6*costLog (FibreScale.enlarge n ε)^2:ℕ):ℝ)*
      fee (FibreScale.enlarge n ε) c (FibreScale.tune ε))

def spent :=
  opening u A extra + (1 + reads w u law A based room + work r)

include w in
theorem first : ((KnownBoard.subgroup u.cover law).index:ℝ) ≤ FibreScale.base n ε :=
  (KnownBoard.branches w.lifted.core u.cover law u.mass).trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (FibreScale.exponent w))

include paid deg order in
theorem invoice :
    (spent w u law A based room r extra:ℝ) ≤ KnownBoard.fee n c ε := by
  rw [spent,Nat.cast_add]
  exact (add_le_add (opening_le w u law A based deg room extra paid)
    (after w r (first w u law) (reads_le w u law A based deg room order))).trans (sum w)

def result : FibreGrid.Reply S (KnownBoard.fee n c ε) :=
  ⟨r.toSmall,spent w u law A based room r extra,
    invoice w u law A based deg room order r extra paid⟩

end QIso.AxisReturn

