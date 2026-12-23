import Quasigroup.KnownSweepBook
import Quasigroup.PointCodePacket
import Quasigroup.KnownSweepRound
import Quasigroup.KnownSweepShade

/-! Run the joint solver on the current action. Reset the stored point permutations immediately after descent, preserving the input invariant at the next layer. -/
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
variable {A' B' : Set α}

structure Pass {α : Type u} [Fintype α] (A B : Set α) (l : List Axis.{u})
    (n c : ℕ) (ε : ℝ) where
  current : Run (Perm α) A B
  ready : PointCode.Packet current l n c ε
  book : Book α l n c ε

namespace Pass
variable (d : Pass A B l n c ε) (P Q : Table α) (a : Ink α)

def start (D : Run (Perm α) A B) (h : PointCode.Packet D l n c ε) : Pass A B l n c ε :=
  ⟨D,h,Book.empty⟩

def advance : Pass (more P A) (more Q B) l n c ε :=
  let j := Call.equality d.current P Q
  let x := PointCode.solve law w count room j d.ready.data d.ready.valid.accounts
  let r := round d.current P Q x.state x.exactSet
  ⟨r.reset,⟨d.ready.data,(d.ready.valid.grow _ w.toWindow x.exactSet).reset⟩,
    d.book.add (Book.one j d.ready.paid x)⟩

def filterPoints : Pass A B l n c ε :=
  let j := Call.colors d.current a
  let x := PointCode.solve law w count room j d.ready.data d.ready.valid.accounts
  ⟨shade d.current a x.state x.exactSet,⟨d.ready.data,d.ready.valid.tint _ w.toWindow a x.exactSet⟩,
    d.book.add (Book.one j d.ready.paid x)⟩

def cast (ha : A = A') (hb : B = B') : Pass A' B' l n c ε :=
  ⟨d.current.changeSets ha hb,d.ready.cast ha hb,d.book⟩

theorem advance_reads (f : Perm α) :
    (d.advance law w count room P Q).current.Reads f ↔
      d.current.Reads f ∧ Run.Product P Q A f := by
  simp only [advance,Run.reset_iff,round_reads]

theorem filter_reads (f : Perm α) :
    (d.filterPoints law w count room a).current.Reads f ↔
      d.current.Reads f ∧ ∀ x ∈ A, a.fit x (f x) := by
  simp only [filterPoints,shade_reads]

end Pass

end QIso.KnownSweep

