import Quasigroup.AxisProductTally
import Quasigroup.AxisProductCombine

/-! Solve every tested module by one common natural cut followed by a walk over the original simple layers. The data for the cut are independent of all those layers. -/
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

variable {I : Type u} [Finite I] (σ : G →* Equiv.Perm I) (cap : Nat.card I ≤ N)
    (R : letI := Adic.perm σ (ZMod p); Section G (I → ZMod p) V)
open Short Schreier Glue

def restrictions : Restricted (source (extend T.keep)) V := by
  letI := Adic.perm σ (ZMod p)
  intro W _ _ _ Q irr
  let S := R.trans Q
  have k := prime_killed σ S
  have h (i : ι) (e : p ≠ pn i) := (quiet i e).trans (on_section Q)
  exact T.inside_cut d (local_to_global k irr d.chart h) h large (fun t => Q.word_zero (pass t))
    facts track k ((permutation σ (ZMod p) cap).section_of S)

def check (g : G) := T.route.test g

omit [Finite G] [Fintype ι] [IsSolvable π.ker] in
theorem check_ok (g : G) : T.check d large g = true ↔ g ∈ source (extend T.keep) :=
  T.route.hit g

def whole : Calls.Solver G V :=
  singleCut (Sims.decides track.points track.ok) (chain G V)
    (T.restrictions d quiet large pass facts track σ cap R) (T.check_ok d large) (T.limit d large)

def active : d.Active large σ p := by
  intro X _ _ _ S _ z q _
  exact T.whole d q large z facts track σ cap S

end Geometry

end QIso.AxisProduct

