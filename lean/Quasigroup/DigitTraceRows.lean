import Quasigroup.DigitTraceCompile
import Quasigroup.LiftMeterSummary

/-! Log all the representatives of the first projection, including rejected terminal comparisons. Such a comparison contributes an empty list. -/
noncomputable section
set_option autoImplicit false
namespace QIso.DigitTrace
open LiftMeter CallCost
open VectorChain
open Short Shifts FlagScan VectorModel Subgroup Isolation
universe u v
variable {G : Type u} [Group G] [Finite G] {J : Subgroup G}
    {L : List G × List G} {r b t : ℕ}
    {Y : Type v} [MulAction G Y] [DecidableEq Y] [Finite Y] {U : List Y} {m : ℕ}
    (sz : Nat.card Y ≤ m) (base : Sims.Base (⊤ : Subgroup G) U) (pos : 0 < m)
set_option maxHeartbeats 980000
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 8192
open Separation
variable {Z : KernelScan.Output G} {p : ℕ}
variable (h : Ready Z b r p) (A : Stage G)
variable (mass : Nat.card G ≤ 2^b) (pol : Adic.Policy Z.cut.J b m (footprint G m p A.board.degree))
set_option synthInstance.maxHeartbeats 190000
set_option maxHeartbeats 1700000
open Glue Schreier
variable (s : Terminals sz base pos h A)


variable {l : Prices} (guide : PricedPolicy pol l)
set_option synthInstance.maxSize 13500
set_option maxHeartbeats 2770000
set_option synthInstance.maxHeartbeats 243000

def branch (g : G) :
    PlanLog (LiftMeter.plan sz base pos h A mass pol g) l := by
  let bg := cutBase base Z.cut.J
  let all := all_keys h.split.2.2.1
  have room := (Nat.card_le_card_of_injective _ Z.cut.J.subtype_injective).trans mass
  exact compileLog (legal sz bg pos Z.files.rows) h.valid (kills h.valid sz bg)
    (Sims.decides sz bg) (enough h.valid sz bg all) all (sectionSize_eq h.valid sz bg)
    pol room guide (atRep A Z.cut.J g) (budget sz base h A g)


def used (g : G) : Log (LiftMeter.traces sz base pos h A mass pol s g).calls l :=
  branch sz base pos h A mass pol guide g (s g)

theorem unused (g : G) (rejected : (s g).val = none) :
    (used sz base pos h A mass pol s guide g).fees = [] :=
  PlanLog.empty (branch sz base pos h A mass pol guide g) (s g) rejected

def batch : Log (LiftMeter.outcome sz base pos h A mass pol s).2 l where
  fees := Z.cut.lists.1.flatMap fun g => (used sz base pos h A mass pol s guide g).fees
  length := by
    simp only [List.length_flatMap,Log.length,LiftMeter.outcome,LiftMeter.rows,List.map_map]
    rfl
  limited k hk := by
    obtain ⟨g,_,e⟩ := List.mem_flatMap.mp hk
    exact (used sz base pos h A mass pol s guide g).limited _ e
  detail := flatBill Z.cut.lists.1 (fun g => (used sz base pos h A mass pol s guide g).fees)
    (fun g => (used sz base pos h A mass pol s guide g).detail)

end QIso.DigitTrace

