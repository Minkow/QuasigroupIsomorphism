import Quasigroup.MatrixCostGeometry
import Quasigroup.MatrixCostPair
import Quasigroup.CallCostInside

/-! For each active simple section, the replay has exactly the mixed charge already recorded in the outer flag. Only the matched-prime estimate is used for the internal tensor bound. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.MatrixCost
open CallCost Mixed Short Schreier Glue
open AxisProduct
open Gluing Tensor AxisSteps Subgroup Separation InnerLayer SliceLift
universe u v w t i j
variable {G : Type u} [Group G] {ι : Type u} {C : ι → Type u} [∀ i, Group (C i)]
    {π : G →* ∀ i, C i} {V : Type u} [AddCommGroup V] [DistribMulAction G V]
    {a b m p : ℕ} {pn : ι → ℕ} (d : Design π pn a b)
    (central : ⁅finalPart G a,π.ker⁆ ≤ (additiveRep G V).ker)
set_option maxHeartbeats 1180000
set_option synthInstance.maxSize 8300

variable [Finite G] [Fintype ι]

set_option synthInstance.maxHeartbeats 150000

open Mixed

variable (quiet : ∀ i, p ≠ pn i → component π a i ≤ (additiveRep G V).ker)

variable [Fact p.Prime] [IsSolvable π.ker] (large : 256*(b+1)^3 < a)
open Planes.PlanarSL
set_option maxHeartbeats 2220000
set_option synthInstance.maxHeartbeats 220000

variable (pass : ∀ t : Fin 3 → Match pn p, wordAct V (d.family large t) [0,1,2] = 0)

variable {n : ℕ}
set_option maxHeartbeats 2630000

open AxisProduct.Geometry
variable [Finite V] (T : Geometry d large p m n)
    {c : ℕ} (facts : Problem.ClassicalFacts.{u,u,u} c) (track : Problem.Track.{u,w} p m G)
    (tor : ∀ x : V, p • x = 0)
set_option maxHeartbeats 3220000
set_option synthInstance.maxHeartbeats 281000
set_option synthInstance.maxSize 11500

open Soluble.Linear
variable {N : ℕ} (powers : Powers (additiveRep G V) N)


variable {l : ℕ} (room : budget N (width V) ≤ l)


variable (S : List (source (extend T.keep))) (P : Patch (groupOf S) V) (w : V)

def active :
    Bill (part d central quiet large pass T facts track tor powers room S P w).2.val
      (width V * quota p m) := by
  letI := soluble (extend T.keep)
  exact MatrixCost.bill (CutRouter.pair d.chart central (extend T.keep) T.route) S
    (T.acts d central large tor powers) (track.down _).ok track.points
    (geometry d central quiet large pass T facts track tor) room P w

omit [AddCommGroup V] [Fact p.Prime] [Finite V] in
theorem allowance {j : ℕ} (space : Room p m j) (bound : width V ≤ 2^(2*j)) :
    width V * quota p m ≤ 2^(22*j) := by
  apply (Nat.mul_le_mul bound space.tensor).trans_eq
  rw [←pow_add]
  congr 1
  omega

end QIso.MatrixCost

