import Quasigroup.AxisProductGeometry

/-! Use the tensor flag on the product image, with the permutation track inherited from the original source. No faithful action on a quotient has to be found. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisProduct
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

namespace Geometry
variable [Finite V] (T : Geometry d large p m n)
    {c : ℕ} (facts : Problem.ClassicalFacts.{u,u,u} c) (track : Problem.Track.{u,w} p m G)
    (tor : ∀ x : V, p • x = 0)
set_option maxHeartbeats 3220000
set_option synthInstance.maxHeartbeats 281000
set_option synthInstance.maxSize 11500

def imageSolver : ImageSolver (left d.chart central (extend T.keep)) V := by
  letI : Module (ZMod p) V := AddCommGroup.zmodModule tor
  letI := units V
  letI := finite_motion V
  let l := T.test.map (action d.chart central p)
  have z : Detector.Bound l.spaces 2 (⊤ : AddSubgroup V) := by
    intro Y _ _ s r
    exact l.degree (T.holds d central large pass) s r
  exact Detector.pullSolve l.fits z (target d.chart central T.keep quiet)
    (target_act d.chart central T.keep quiet) facts
    ((track.down (source (extend T.keep))).down (left d.chart central (extend T.keep)))

def matrix : MatrixSolver.{u,u,u} (left d.chart central (extend T.keep)) V :=
  fromImage ((track.down (source (extend T.keep))).down (left d.chart central (extend T.keep))).ok tor
    (T.imageSolver d central quiet large pass facts track tor)

end Geometry

end QIso.AxisProduct

