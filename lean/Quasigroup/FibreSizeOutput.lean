import Quasigroup.FibreSizeTerminal
import Quasigroup.FibreLeafFinish

/-! Control the actual terminal list, including duplicate policy. Empty replies need no generators. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreSize
open Glue Glue.Active Glue.Family Finset
universe u
variable {α O : Type u} [Fintype α] [Group O] {P : Table α} {V : Family P}
    {a k n : ℕ} {b : V.Names → ℝ} {C : Call V a b O}
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 17500
open FibrePass Short Schreier Gluing.Patch
variable {X : Type u}
variable (t : Input C X n k)
open FibreLeaf
variable {R : C.Reduction} (d : Data R)

theorem shift_length : d.shifts.length = R.shifts.ncard := by
  have h : R.shifts = ↑d.shifts.toFinset := by
    rw [←d.all]
    ext x
    simp
  rw [h,Set.ncard_coe_finset,List.toFinset_card_of_nodup d.once]

theorem returned :
    FibreLift.width (finish d).val ≤ FibreLift.width d.answer.state + R.shifts.ncard := by
  rw [←shift_length d]
  exact (FibreLeaf.finish d).length

variable {m : C.Ready} {full : C.A.Full} {endCase : entire C.K}

include t in
theorem terminal (v : Data (C.terminal m full endCase)) :
    FibreLift.width (finish v).val ≤ Nat.log2 (Nat.card C.G) + Nat.card V.Names*n^k := by
  refine (returned v).trans (Nat.add_le_add ?_ (slot_bound t m full endCase))
  have h := v.answer.thin.trans_lt (Nat.lt_log2_self (n := Nat.card C.G))
  have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h
  omega
end QIso.FibreSize

