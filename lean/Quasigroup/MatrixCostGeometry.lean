import Quasigroup.MatrixCostPull
import Quasigroup.AxisProductSolver

/-! Use the actual detector, flag and sifting tables of the geometric matrix entry point. No auxiliary action on an unknown quotient is selected. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.MatrixCost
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

variable [Finite V] (T : Geometry d large p m n)
    {c : ℕ} (facts : Problem.ClassicalFacts.{u,u,u} c) (track : Problem.Track.{u,w} p m G)
    (tor : ∀ x : V, p • x = 0)
set_option maxHeartbeats 3220000
set_option synthInstance.maxHeartbeats 281000
set_option synthInstance.maxSize 11500

def geometryImage : Images (T.imageSolver d central quiet large pass facts track tor)
    (width V * quota p m) := by
  letI : Module (ZMod p) V := AddCommGroup.zmodModule tor
  letI := units V
  letI := finite_motion V
  let l := T.test.map (action d.chart central p)
  have z : Detector.Bound l.spaces 2 (⊤ : AddSubgroup V) := by
    intro Y _ _ s r
    exact l.degree (T.holds d central large pass) s r
  exact pulled l.fits z (target d.chart central T.keep quiet)
    (target_act d.chart central T.keep quiet) facts
    ((track.down (source (extend T.keep))).down (left d.chart central (extend T.keep)))

def geometry : Charge (T.matrix d central quiet large pass facts track tor)
    (width V * quota p m) :=
  byProjection tor (tables ((track.down (source (extend T.keep))).down
    (left d.chart central (extend T.keep))).ok)
    (geometryImage d central quiet large pass T facts track tor)

end QIso.MatrixCost

