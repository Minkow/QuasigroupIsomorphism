import Quasigroup.SourcePlanRoute
import Quasigroup.WindowRunPolynomial

/-! Count list entries offered at a step, including entries after the first hit. Both terminal and nonterminal visits receive one unit. Each positive exit also reserves the frame and word-selection scans. A record of a failed test incurs the same schedule as a successful test. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.SourcePlan
open Finset Geometry
universe u v
set_option maxHeartbeats 1450000
set_option synthInstance.maxSize 14200
set_option synthInstance.maxHeartbeats 260000
open Agenda Geometry.Stage Geometry.ZScale
variable {α : Type u} [Fintype α] {P : Table α}
  {H : Stage P} {s : Stack.Scale} {n z : ℕ} {p : Page H}
  {C D : Config P} {k : ℕ}
variable {K : Stage P} {L : List (Page H)}

def early (p : Page H) := (pairs (H.scope p.mark).Orbits).length

def full (p : Page H) (z : ℕ) :=
  early p + (schedule (H.localMark p.mark) (B z) (bound z) (z^12)).length

def blocks (W : Chart p n z) := (pairs ↥W.U.extension).length + WindowRun.ticket W.U n

def scans : {C D : Config P} → {k : ℕ} → Event n z C D k → ℕ
  | _,_,_,.start _ _ => 0
  | _,_,_,.pop _ _ _ => 0
  | _,_,_,.single p _ _ _ _ => p.mark.toList.length
  | _,_,_,.rapid p _ _ _ => early p
  | _,_,_,.gap p _ _ => full p z
  | _,_,_,.pair p _ W _ _ _ => full p z + blocks W
  | _,_,_,.joint p _ W _ => full p z + blocks W

def visits : {C : Config P} → Route n z C → ℕ
  | _,.done _ => 1
  | _,.more e u => 1 + scans e + visits u

variable (b : Setup α n z s)
include b

theorem orbit_le (H : Stage P) : Fintype.card H.Orbits ≤ n :=
  (Fintype.card_le_of_surjective _ H.onto).trans b.ambient

theorem local_le (p : Page H) : Fintype.card (H.scope p.mark).Orbits ≤ n :=
  (Fintype.card_le_of_surjective _ (H.scope p.mark).onto).trans
    ((H.local_card p.mark).trans b.ambient)

theorem early_le (p : Page H) : early p ≤ n^2 := by
  rw [early,pairs_length]
  exact Nat.pow_le_pow_left (local_le b p) _

theorem full_le (p : Page H) : full p z ≤ n^2+n^(9*z^12) :=
  Nat.add_le_add (early_le b p) (schedule_le b.ready.lowerN (fit b.ready.largeZ)
    (sizes b.ready).1 (sizes b.ready).2 (local_le b p))

theorem blocks_le (W : Chart p n z) : blocks W ≤ n^2+n^(2*z^12) := by
  rw [blocks,pairs_length,Fintype.card_coe]
  have sub := (card_le_univ (H.localMark p.mark)).trans (local_le b p)
  exact Nat.add_le_add (Nat.pow_le_pow_left
    ((card_le_univ W.U.extension).trans ((H.local_card _).trans b.ambient)) _)
    (WindowRun.ticket_le W.U b.ready sub (sizes b.ready).2 (sizes b.ready).1)

end QIso.SourcePlan

