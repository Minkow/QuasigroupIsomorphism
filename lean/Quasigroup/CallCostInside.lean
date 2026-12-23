import Quasigroup.CallCostFits
import Quasigroup.CallCostPair
import Quasigroup.AxisProductCombine

/-! Return the exact counter from the geometric mixed solve. It includes terminal overhead and the full allowance per block leaf. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.CallCost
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

variable (B : Subgroup (Row pn p (Covering π a)))
set_option synthInstance.maxHeartbeats 150000

open Mixed
variable {J : Type t}
local notation "Aut" => (AddMonoid.End V)ˣ

variable (quiet : ∀ i, p ≠ pn i → component π a i ≤ (additiveRep G V).ker)

variable [Fact p.Prime] [IsSolvable π.ker] (large : 256*(b+1)^3 < a)
open Planes.PlanarSL
set_option maxHeartbeats 2220000
set_option synthInstance.maxHeartbeats 220000
local notation "End" => AddMonoid.End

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

def part : Task (source (extend T.keep)) V l := by
  letI := soluble (extend T.keep)
  exact PairTask.task (CutRouter.pair d.chart central (extend T.keep) T.route)
    (T.acts d central large tor powers) (track.down _).ok track.points
    (T.matrix d central quiet large pass facts track tor) room

theorem part_erases :
    erase (part d central quiet large pass T facts track tor powers room) =
      T.inside_cut d central quiet large pass facts track tor powers := rfl

theorem part_bound :
    Fits (part d central quiet large pass T facts track tor powers room) (budget N (width V)) := by
  letI := soluble (extend T.keep)
  intro S P w
  exact ((CutRouter.pair d.chart central (extend T.keep) T.route).answer S
    (T.acts d central large tor powers) (track.down _).ok track.points
    (T.matrix d central quiet large pass facts track tor) P w).within

end QIso.CallCost

