import Quasigroup.CallCostLedger
import Quasigroup.CallCostScale

/-! Uniform order bound for the mixed charges below a single active solve. The presentation degree bound, active coefficient prime and geometric rank are separate inputs. -/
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

theorem uniform {j : ℕ} (pos : 0 < j) (size : N ≤ 2^j)
    (field : p ≤ 2^j) (index : n ≤ 2^(28*j)) :
    let L := ledger d quiet large pass T facts track σ cap R S P w
    let ans := T.whole d quiet large pass facts track σ cap R S P w
    (reply ans.val).Correct (fun g => P.error g = w) ∧
      L.length ≤ n*N ∧ L.sum ≤ 2^(112*j) := by
  intro L ans
  have h := T.counted d quiet large pass facts track σ cap R S P w
  refine ⟨h.2,(original d quiet large pass T facts track σ cap R S P w).le.trans h.1,?_⟩
  exact (weighted d quiet large pass T facts track σ cap R S P w).trans
    (one_run pos size index (slot_count σ cap field R))

end QIso.CallCost

