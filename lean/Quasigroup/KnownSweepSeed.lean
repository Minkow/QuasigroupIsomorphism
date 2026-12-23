import Quasigroup.KnownSweepFinish
import Quasigroup.TallyRoot
import Quasigroup.CarryInitial

/-! The initial group has no hidden cost. Run the new comparison algorithm at every proposed root image and store its actual answer. -/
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
variable (P Q : Table α) (x y : α)

theorem vacant (win : Window n c ε) :
    Carry.volume ([] : List Axis.{u}) ≤ 2 * Real.logb 2 n := by
  simp only [Carry.volume,List.map_nil,List.sum_nil]
  linarith [Entropy.Window.lg_ge win.big]

def rootRun :=
  complete law w count (vacant.{u} w.toWindow) (Sweep.start x y)
    (PointCode.Packet.seed w.toWindow x y)
    (initial_set P x).symm (Ink.point x y) (first Q y)

theorem root_exact :
    (firstTask P Q x y).Exact (rootRun law w count P Q x y).value :=
  fun f => (bootState_ok P Q x y f).trans
    (complete_iff law w count (vacant.{u} w.toWindow) (Sweep.start x y)
      (PointCode.Packet.seed w.toWindow x y)
      (initial_set P x).symm (Ink.point x y) (first Q y) f).symm

def seed : StageResult (Sweep.boot P Q x y) [] n c ε := by
  let r := rootRun law w count P Q x y
  have p := root_exact law w count P Q x y
  exact ⟨(firstTask P Q x y).install r.value p,fun f =>
    ((firstTask P Q x y).result p f).trans
      ((firstTask P Q x y).result (bootState_ok P Q x y) f).symm,r.book⟩

theorem seed_count :
    (seed law w count P Q x y).book.tries = 0 ∧
    (seed law w count P Q x y).book.calls.length ≤ n+2 :=
  complete_count law w count (vacant.{u} w.toWindow) (Sweep.start x y)
    (PointCode.Packet.seed w.toWindow x y)
    (initial_set P x).symm (Ink.point x y) (first Q y)

end QIso.KnownSweep

