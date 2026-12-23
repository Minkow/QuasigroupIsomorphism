import Quasigroup.KnownSweepLoad

/-! Changing only the target carrier and the colors is a separate operation with at most one comparison. It includes the initial and final checks of a guide. -/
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
open Finset
variable {H' : Stage P} {K' : Stage Q}
    (o : Sheet H K) (cert : PointCode.Record o l (Follow.price n (tableZ n ε)))
    (K' : Stage Q) (a : Ink α)

variable (e : H.S = H'.S)

include e in
theorem renew_exact :
    (Problem.extending o (H' := H') (le_of_eq e) K' a).Exact
      (renew law w count room o cert K' a).value :=
  fun f => (Problem.renew_exact o K' a e f).trans (renew_iff law w count room o cert K' a f).symm

def repeated : Recorded α l n c ε (Sheet H' K') :=
  let r := renew law w count room o cert K' a
  ⟨(Problem.extending o (H' := H') (le_of_eq e) K' a).install r.value
    (renew_exact law w count room o cert K' a e),r.book⟩

theorem repeated_iff (f : Perm α) :
    f ∈ (repeated law w count room o cert K' a e).value.data.read.accepts ↔
      f ∈ o.data.read.accepts ∧ Rows H' K' a f :=
  (Problem.extending o (H' := H') (le_of_eq e) K' a).result
    (renew_exact law w count room o cert K' a e) f

end QIso.KnownSweep

