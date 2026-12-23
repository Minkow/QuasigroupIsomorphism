import Quasigroup.RefineScanMarked
import Quasigroup.TrimChoose

/-! Peel perpendicular hyperbolic pairs in the original vector table. Retain all split vectors with their scaled quadratic values. Neither a normalized form nor a Witt decomposition is given to the algorithm. -/
set_option autoImplicit false
namespace QIso.PlaneScan
open CyclicScan Short Module FlagScan Schreier
universe u v w
open CyclicField FormScan
variable {G : Type u} [Group G] {X : Type v} [AddCommGroup X] [DistribMulAction G X]
    (S : List G) (D : Data G X)
set_option maxHeartbeats 720000
variable (B : FormScan.Table D.V) (U : D.V → D.V)

abbrev Points := List (D.V × D.V)

def canUse (z : D.V × D.V) :=
  letI := D.table.dec
  decide (B z.1 z.1 = 0 ∧ B z.2 z.2 = 0 ∧ B z.2 z.1 ≠ 0 ∧ U z.1 = 0 ∧ U z.2 = 0)

def pick (L : List D.V) := (L.product L).find? (canUse D B U)

def remainder (L : List D.V) (u v : D.V) :=
  letI := D.table.dec
  L.filter fun z => decide (B u z = 0 ∧ B v z = 0)

def appendPair (u v : D.V) (R : Points D) : Points D :=
  D.keys.flatMap fun a => D.keys.flatMap fun b => R.map fun z =>
    (D.mul a u + D.mul b v + z.1,D.mul a (D.mul b (B v u)) + z.2)

def peel : ℕ → List D.V → Option (Points D)
  | 0,_ => some [(0,0)]
  | k+1,L =>
    (pick D B U L).bind fun z =>
      (peel k (remainder D B L z.1 z.2)).map (appendPair D B z.1 z.2)

def chart (n : ℕ) : Points D :=
  match peel D B U n D.table.entries with
  | some R => R
  | none => (peel D B 0 n D.table.entries).getD []

end QIso.PlaneScan

