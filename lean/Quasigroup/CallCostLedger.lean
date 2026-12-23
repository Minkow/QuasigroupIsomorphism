import Quasigroup.CallCostAggregate
import Quasigroup.CallCostActive
import Quasigroup.AxisProductCount

/-! The original layer count is the length of this ledger. Its sum is the mixed solver charge, including the reserve for each block leaf. -/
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

variable (S : List G) (P : Patch (groupOf S) V) (w : V)
set_option maxHeartbeats 4340000
set_option synthInstance.maxHeartbeats 321000

def ledger : List ℕ :=
  let ok := Sims.decides track.points track.ok
  let q := Calls.partition (source (extend T.keep)) (internal S) (T.check_ok d large) ok
    (T.limit d large) (internal_all S)
  allCosts ok (chain G V) (byLayer d quiet large pass T facts track σ cap R) q P w

theorem original :
    (ledger d quiet large pass T facts track σ cap R S P w).length =
      T.count d quiet large pass facts track σ cap R S P w := by
  let ok := Sims.decides track.points track.ok
  let q := Calls.partition (source (extend T.keep)) (internal S) (T.check_ok d large) ok
    (T.limit d large) (internal_all S)
  exact same_count ok (chain G V) (byLayer d quiet large pass T facts track σ cap R) q P w

theorem weighted :
    (ledger d quiet large pass T facts track σ cap R S P w).sum ≤ n * budget N (width V) := by
  let ok := Sims.decides track.points track.ok
  let q := Calls.partition (source (extend T.keep)) (internal S) (T.check_ok d large) ok
    (T.limit d large) (internal_all S)
  exact (aggregate ok (chain G V) (byLayer d quiet large pass T facts track σ cap R) q P w
    (fun Q h => byLayer_cost d quiet large pass T facts track σ cap R Q h)).trans
      (Nat.mul_le_mul_right _ q.few)

end QIso.CallCost

