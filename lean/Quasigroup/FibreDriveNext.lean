import Quasigroup.FibreDriveStop

/-! Translate a child answer back through the actual subgroup inclusion. A restart after a unary restriction enters the projection phase. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreDrive
open Glue Glue.Active Glue.Family Finset
universe u
variable {α O : Type u} [Fintype α] [Group O] {P : Table α} {V : Family P}
    {a k n : ℕ} {b : V.Names → ℝ} {C : Call V a b O}
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 17500
open FibrePass Short Schreier Gluing.Patch
variable {X : Type u}
variable (t : Input C X n k)

def add {D : Call V a b O} {i : Mode} (u : Result C i)
    {p f : Bool} (q : Log D p) (g : Nat.card D.G ≤ Nat.card C.G)
    (h : Nat.card D.H ≤ Nat.card C.H) (w : State C.H)
    (e : C.Run f (q.nodes+1) (reply w)) : Log C f where
  nodes := q.nodes+1
  state := w
  run := e
  calls := fee u :: q.calls
  count := Nat.succ_le_succ q.count
  paid N x y := by
    rw [List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm (fee u)]
    exact Nat.add_le_add (q.paid N (g.trans x) (h.trans y)) (fee_le u N x)

def project (u : Result C .base) (p : C.BasePass) (q : Log p.next true) : Log C false :=
  add u q le_rfl (Nat.card_le_card_of_injective _ p.s.W.subtype_injective)
    (send p.s.W.subtype p.s.r q.state)
    (by rw [reply_send]; exact .project p q.run)

def unary (m : C.Ready) (pos : 1 < C.activeSize) (bad : ¬ C.A.Full)
    (u : Result C .unary) (p : C.UnaryPass) (q : Log p.next false) : Log C true :=
  add u q le_rfl (Nat.card_le_card_of_injective _ p.s.W.subtype_injective)
    (send p.s.W.subtype p.s.r q.state)
    (by rw [reply_send]; exact .unary m pos bad p q.run)

end QIso.FibreDrive

