import Quasigroup.FibreLedgerTrace

/-! A failed projection charges its own chain. A terminal node contributes its internal projected searches under the per-node bound. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreLedger
open Glue Glue.Active Glue.Family Finset
universe u
variable {α O : Type u} [Fintype α] [Group O] {P : Table α} {V : Family P}
    {a k n : ℕ} {b : V.Names → ℝ} {C : Call V a b O}
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 17500
open FibrePass Short Schreier Gluing.Patch
variable {X : Type u}
variable (t : Input C X n k)
open FibreAction FibreDrive
variable {M d per : ℕ}
def failed (D : Frame C M) {i : Mode} (u : Result C i) (bill : {q : ℕ // q ≤ per}) {p : Bool} (e : C.Run p 1 .no) :
    Trace t M per p where
  toLog := stop u e
  cost := restrictCost t D
  links := bill.val
  paidLinks := bill.property.trans_eq (one_mul _).symm
  short _ _ _ := Nat.zero_le _
  paidTables _ _ h := (restrict_bound t D h).trans_eq (one_mul _).symm

def identity (m : C.Ready) (done : C.activeSize = 1) : Trace t M per true where
  toLog := unit t m done
  cost := 0
  links := 0
  paidLinks := Nat.zero_le _
  short _ _ h := h rfl done
  paidTables _ _ _ := Nat.zero_le _

def terminal (m : C.Ready) (pos : 1 < C.activeSize) (full : C.A.Full)
    (last : entire C.K) (x : FibreLeaf.Data (C.terminal m full last) × {z : ℕ // z ≤ per}) :
    Trace t M per true where
  toLog := leaf m pos full last (FibreLeaf.finish x.1).val (FibreLeaf.finish x.1).property
  cost := 0
  links := x.2.val
  paidLinks := x.2.property.trans_eq (one_mul _).symm
  short _ r _ := (FibreSize.terminal t x.1).trans (Nat.add_le_add r.log r.axis)
  paidTables _ _ _ := Nat.zero_le _
end QIso.FibreLedger

