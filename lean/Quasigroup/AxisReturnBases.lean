import Quasigroup.AxisReturnFuel
import Quasigroup.FibreActionLabels

/-! The visible deck and the tuple base are explicit lists. Their lengths fit independently of the order of the joint group. -/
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

include w deg room in
omit [Finite G] in
theorem bases : (KnownBoard.base l A.labels.entries).length ≤ 2^(AxisScale.height n ε) := by
  let z := tableZ n ε
  let d := costLog n
  let x := z^7*d
  have lo : 3 ≤ z^7 := (show 3 ≤ z from (by decide : 3 ≤ 20000000).trans
    (window w).many).trans (Nat.le_self_pow (by decide) _)
  have p : 1 ≤ d := Nat.succ_pos _
  have t : 2 + d ≤ x := (show 2+d ≤ 3*d by omega).trans (Nat.mul_le_mul_right _ lo)
  have e : 2*(2*d) ≤ 2^x := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) t
    rw [pow_add] at h
    have := Nat.lt_two_pow_self (n := d)
    omega
  have a := (alphabet_size A.labels).trans_le (deg.trans (enlarge_le w))
  refine (KnownBoard.short A.labels.entries (tuples w.core.big room)).trans
    ((Nat.add_le_add a e).trans ?_)
  rw [←two_mul,←pow_succ',AxisScale.height,Nat.mul_assoc 8]
  exact Nat.pow_le_pow_right (by decide) (show x+1 ≤ 8*x by omega)

include w deg room in
omit [Finite G] in
theorem cards : Nat.card (Domain A.X l) ≤ 2^(AxisScale.height n ε) :=
  (base_size (by have := w.lifted.core.big; omega : 0 < FibreScale.enlarge n ε) deg
    (room.trans (mul_le_mul_of_nonneg_left (FibreScale.higher w) (by norm_num)))).trans (whole w)

end QIso.AxisReturn

