import Quasigroup.KnownSweepSingle
import Quasigroup.KnownSweepRepeat

/-! Pass each actual sheet forward. Its accepted maps agree with the reference checkpoint, which transfers the register certificate without identifying representatives or lists. -/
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
    (cert : PointCode.Record o l (((tableZ n ε ^ 6:ℕ):ℝ)*Real.logb 2 n))
    (r : List I)
set_option maxHeartbeats 3900000

structure StageResult {H : Stage P} {K : Stage Q} (ref : Sheet H K)
    (l : List Axis.{u}) (n c : ℕ) (ε : ℝ) where
  sheet : Sheet H K
  same : ∀ f, f ∈ sheet.data.read.accepts ↔ f ∈ ref.data.read.accepts
  book : Book α l n c ε

variable (d : StageResult (guide.checkpoint o r) l n c ε)

def inherited : PointCode.Record d.sheet l (Follow.price n (tableZ n ε)) :=
  ⟨cert.data,(cert.good.named count (pow_pos w.ready.largeZ.pos _)
    (guide.prior o r) (guide.blocks o r)).same (fun f h => (d.same f).mp h)⟩

def beginWalk : StageResult (guide.checkpoint o []) l n c ε := by
  let t := repeated law w count room o cert (Names.portion K guide.dst [])
    (Guide.paint o S T a) (Names.nil H guide.src).symm
  refine ⟨t.value,?_,t.book⟩
  intro f
  simp only [t,Guide.checkpoint,Names.walk,repeated_iff,Problem.unchanged_iff]

def insertPoint (i : I) : StageResult (guide.checkpoint o (i::r)) l n c ε := by
  let t := single law w count room d.sheet (inherited w count guide o cert r d)
    (Names.point H guide.src i) (H' := Names.portion H guide.src (i::r))
    (Names.inserting H guide.src r i (Names.point_in H guide.src i))
    (Names.portion K guide.dst (i::r)) (Guide.paint o S T a)
  refine ⟨t.value,?_,d.book.add t.book⟩
  intro f
  simp only [t,single_iff,d.same,Guide.checkpoint,Names.walk,Problem.single_iff]

def walk : (r : List I) → StageResult (guide.checkpoint o r) l n c ε
  | [] => beginWalk law w count room guide o cert
  | i::r => insertPoint law w count room guide o cert r (walk r) i

end QIso.KnownSweep

