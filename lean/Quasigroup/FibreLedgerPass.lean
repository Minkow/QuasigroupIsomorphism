import Quasigroup.FibreLedgerEnd

/-! The first projection reinitializes the input bound even if the next ready call has trivial kernel. A unary restriction goes through a fresh projection. -/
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
variable (D : Frame C M) {r : C.H} {L : List C.H}

theorem short_list {i : Mode} {z : Result C i} (e : restore t z = some (r,L)) (u : Room C n d) :
    L.length ≤ d + n*n^k := by
  have h := u.restore t z
  rw [e] at h
  exact h

def first (z : Result C .base) (bill : {q : ℕ // q ≤ per}) (e : restore t z = some (r,L))
    (f : C.B.projected = coset r (groupOf L)) (y : Trace (rows t r L f) M per true) :
    Trace t M per false where
  toLog := project z (restrictRows r L f) y.toLog
  cost := restrictCost t D + y.cost
  links := bill.val + y.links
  paidLinks := next bill.property y.paidLinks
  short d u _ := by
    have s := y.short d (u.first _) (fun _ _ =>
      (row_length t r L f).trans_le (short_list t e u))
    exact (sent (restrictRows r L f).s.W.subtype _ y.state).trans_le s
  paidTables d u h := by
    have q := (row_length t r L f).trans_le (short_list t e u)
    exact next (restrict_bound t D h) (y.paidTables d (u.first _) (by omega))

def cut (m : C.Ready) (pos : 1 < C.activeSize) (bad : ¬ C.A.Full)
    (z : Result C .unary) (bill : {q : ℕ // q ≤ per}) (e : restore t z = some (r,L))
    (f : C.D.unaryTest C.B = coset r (groupOf L)) (y : Trace (axis t r L f) M per false) :
    Trace t M per true where
  toLog := unary m pos bad z (restrictUnary r L f) y.toLog
  cost := restrictCost t D + y.cost
  links := bill.val + y.links
  paidLinks := next bill.property y.paidLinks
  short _ u _ := (sent (restrictUnary r L f).s.W.subtype _ y.state).trans_le
    (y.enter (u.unary _))
  paidTables d u h := by
    have q := (axis_length t r L f).trans_le (short_list t e u)
    exact next (restrict_bound t D h) (y.paidTables d (u.unary _) (by omega))
end QIso.FibreLedger

