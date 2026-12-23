import Quasigroup.AxisProductSolver

/-! After the natural cut, the new left action and the original soluble kernel meet the mixed hypotheses. Restriction of the operator identity uses the source group alone. -/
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

open Soluble.Linear
variable {N : ℕ} (powers : Powers (additiveRep G V) N)

include tor powers in
omit [Finite V] in
omit [IsSolvable π.ker] in
theorem acts : Actions (left d.chart central (extend T.keep)) (right (extend T.keep)) V p N := by
  refine ⟨?_,tor,powers.pull ((source (extend T.keep)).subtype.comp (right (extend T.keep)).subtype)⟩
  intro x y v
  exact DFunLike.congr_fun (congrArg Units.val (commute d.chart central _ x y).eq) v

def inside_cut : Calls.Solver (source (extend T.keep)) V := by
  letI := soluble (extend T.keep)
  exact (CutRouter.pair d.chart central (extend T.keep) T.route).solver (T.acts d central large tor powers)
    (track.down _).ok track.points (T.matrix d central quiet large pass facts track tor)

def runWith {test : G → Bool} (ok : ∀ g, test g = true ↔ g ∈ source (extend T.keep)) :
    Calls.Solver G V :=
  Calls.afterCut ok (Sims.decides track.points track.ok) (T.limit d large)
    (T.inside_cut d central quiet large pass facts track tor powers)

def solve : Calls.Solver G V :=
  T.runWith d central quiet large pass facts track tor powers
    T.route.hit

end Geometry

end QIso.AxisProduct

