import Quasigroup.CallCostWidth
import Quasigroup.CallCostInside
import Quasigroup.CallCostLayer
import Quasigroup.AxisProductActive

/-! Use the exact same simple sections as the active solver. The common ambient bound only aligns types. Each returned count satisfies the smaller budget of its own layer. -/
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


variable {I : Type u} [Finite I] (σ : G →* Equiv.Perm I) (cap : Nat.card I ≤ N)
    (R : letI := Adic.perm σ (ZMod p); Section G (I → ZMod p) V)
open Short Schreier Glue

def byLayer : LayerTasks (source (extend T.keep)) V (budget N (width V)) := by
  letI := Adic.perm σ (ZMod p)
  intro W _ _ _ Q irr
  let S := R.trans Q
  have k := prime_killed σ S
  have h (i : ι) (e : p ≠ pn i) := (quiet i e).trans (on_section Q)
  exact part d (local_to_global k irr d.chart h) h large (fun t => Q.word_zero (pass t))
    T facts track k ((permutation σ (ZMod p) cap).section_of S)
    (mono (Nat.log_mono_right Q.size))

theorem byLayer_erase :
    @Eq (Restricted (source (extend T.keep)) V)
      (layers (byLayer d quiet large pass T facts track σ cap R))
      (T.restrictions d quiet large pass facts track σ cap R) := rfl

theorem byLayer_cost {W : Type u} [AddCommGroup W] [DistribMulAction G W] [Finite W]
    (Q : Section G V W) (irr : Simple G W) :
    Fits (byLayer d quiet large pass T facts track σ cap R Q irr) (budget N (width W)) := by
  letI := Adic.perm σ (ZMod p)
  let S := R.trans Q
  have k := prime_killed σ S
  have h (i : ι) (e : p ≠ pn i) := (quiet i e).trans (on_section Q)
  exact part_bound d (local_to_global k irr d.chart h) h large (fun t => Q.word_zero (pass t))
    T facts track k ((permutation σ (ZMod p) cap).section_of S)
    (mono (Nat.log_mono_right Q.size))

end QIso.CallCost

