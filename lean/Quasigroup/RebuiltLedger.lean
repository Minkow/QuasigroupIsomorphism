import Quasigroup.RebuiltTree
import Quasigroup.StackVisits

/-! Every actual visit produces a paid ledger. Repeated vertices are counted with multiplicity. Ordinary subcalls consume a common per-comparison budget. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Rebuilt
open Equiv Finset Follow Agenda Geometry Carry KnownBoard KnownSweep PrimeCuts
universe u v w t
variable {α : Type u} [Fintype α] {P Q : Table α} {H : Stage P} {K : Stage Q}
  {C D : Config P} {s : Stack.Scale} {n z k c : ℕ} {p : Page H} {L : List (Page H)}
  {l : List Axis.{u}} {ε : ℝ}
set_option maxHeartbeats 2900000
set_option synthInstance.maxSize 17400
set_option synthInstance.maxHeartbeats 310000
variable (law : Laws.{u} c) (w : FibreScale.Ready n c ε)
    (b : Agenda.Setup α n (tableZ n ε) s)
    (room : Carry.volume l ≤ 2*Real.logb 2 n)
open Stack
variable (t : Terminal P Q)
variable (x : α) (plan : Route n (tableZ n ε) (Agenda.initial P x))
variable (a : ℕ)

def ledger :=
  let I := instrument law w b t x (SourcePlan.plan P b x).path
  (visits (Prod.fst ∘ I) (fuel a n) Vertex.start).map (Prod.snd ∘ I)

theorem entries (large : s.a ≤ a) :
    (ledger law w b t x a).length = (tree law w b t x a).nodes := by
  have u := (legal law w b t x (SourcePlan.plan P b x).path).sized
  have v : weight (measure (Vertex.start : Vertex P Q s n c ε)) < fuel a n :=
    enough_fuel b.positive b.d_eq large
  rw [ledger,List.length_map]
  exact u.visits_length (x := .start) v

def units := ((ledger law w b t x a).map Report.fee).sum

def work := ((ledger law w b t x a).map fun r => r.record.work).sum

def queries := ((ledger law w b t x a).map fun r => r.record.calls.length).sum

theorem unit_bound (large : s.a ≤ a) :
    units law w b t x a ≤ (tree law w b t x a).nodes*Tally.allowance n (tableZ n ε) := by
  rw [← entries law w b t x a large]
  exact Miller.Count.sum _ _ fun r _ => r.bound

theorem query_bound : queries law w b t x a ≤ units law w b t x a :=
  List.sum_le_sum fun r _ => (Nat.le_add_left _ _).trans r.includes

theorem inner_bound : (work law w b t x a : ℝ) ≤
    (queries law w b t x a : ℝ) * KnownBoard.cost n c ε := by
  unfold work queries
  induction ledger law w b t x a with
  | nil => simp
  | cons r rest ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,
      Nat.cast_add,Nat.cast_add,add_mul]
    exact add_le_add r.record.cap ih

def nameWork := ((ledger law w b t x a).map Report.names).sum

theorem name_bound : (nameWork law w b t x a : ℝ) ≤
    (units law w b t x a : ℝ) * BatchVisit.rate n c ε := by
  unfold nameWork units
  induction ledger law w b t x a with
  | nil => simp
  | cons r rest ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,
      Nat.cast_add,Nat.cast_add,add_mul]
    exact add_le_add r.priced ih

end QIso.Rebuilt

