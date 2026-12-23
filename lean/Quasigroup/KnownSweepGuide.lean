import Quasigroup.KnownSweepLog

/-! A complete guide can be replayed with the joint solver, with one accounting unit per actual comparison including the failed proposals. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.KnownSweep
open Carry Wiring Equiv Short Schreier
universe u v w t
variable {α : Type u} {G : Type u} [Group G] {l : List Axis.{u}}
    {d z n c : ℕ}
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 14800
set_option synthInstance.maxHeartbeats 290000
open Factors Clifford PrimeCuts Tensor.Problem Shifts
variable {ε : ℝ}
open Sweep KnownBoard Glue
variable {X Y : Type u} {s : State (Perm α)} {r : Perm α} {L : List (Perm α)}
open Grow Geometry Follow
variable [Fintype α] (law : Laws.{u} c) (w : Room n c ε)
    (count : Fintype.card α ≤ n) (room : Carry.volume l ≤ 2 * Real.logb 2 n)
    {A B : Set α} {P Q : Table α} {H : Stage P} {K : Stage Q} {a : Ink α}
set_option maxHeartbeats 3200000
open Agenda
variable {I : Type v} {S : Finset H.Orbits} {T : Finset K.Orbits} {stage : Stack.Scale}
    (guide : Guide H K S T a I) (o : Sheet H K)
    (ready : Agenda.Setup α n (tableZ n ε) stage)
    (cert : Certified o l (((tableZ n ε ^ 6:ℕ):ℝ)*Real.logb 2 n))

def bill :=
  spent law w ready.ambient room (guide.measured o).log
    (KnownBoard.groups law w.toWindow guide o ready cert room)

theorem bound :
    (bill law w room guide o ready cert : ℝ) ≤
      ((guide.list.length * (n*(n+2))+2 : ℕ) : ℝ) * cost n c ε :=
  (total law w ready.ambient room (guide.measured o).log
    (KnownBoard.groups law w.toWindow guide o ready cert room)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
        (guide.comparisons o ready.ambient).2.1) (by unfold cost; positivity))

end QIso.KnownSweep

