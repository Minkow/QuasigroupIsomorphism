import Quasigroup.LayerBillLive
import Quasigroup.LayerBillActive
import Quasigroup.CallCostScreen

/-! Combine the mixed replay and the soluble branch at the original prime screen. The no-row route cannot call the tensor code. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.LayerBill
open CallCost MatrixCost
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


variable {I : Type u} [Finite I] (σ : G →* Equiv.Perm I) (cap : Nat.card I ≤ N)
    (R : letI := Adic.perm σ (ZMod p); Section G (I → ZMod p) V)
open Short Schreier Glue

variable {member : G → List G → Bool} (ok : ∀ g S, member g S = true ↔ g ∈ groupOf S)
    {j : ℕ} (pos : 0 < j) (size : N ≤ 2^j) (hp : p ≤ 2^j) (index : n ≤ 2^(28*j))
set_option maxHeartbeats 4380000
set_option synthInstance.maxHeartbeats 362000


def design (space : MatrixCost.Room p m j) :
    Read (byDesign d large T facts track σ cap ok pos size hp index) (2^(22*j)) := by
  unfold byDesign
  apply menu
  letI := Adic.perm σ (ZMod p)
  intro W _ _ _ S tor z off _
  have e (i : ι) := intrinsic d.chart.full d.chart.central_perfect d.chart.onto_roof
    (additiveRep G W) (d.chart.axis_perfect i)
  intro L P w
  exact inside d (fun i r => (e i).mp (off i r)) large z T facts track σ cap S space size hp L P w

def noneActive (v : Chart π pn a b) (missing : ∀ i, p ≠ pn i) :
    Read (noRow large σ cap ok pos size hp v missing) (2^(22*j)) := by
  unfold noRow
  apply menu
  letI := Adic.perm σ (ZMod p)
  intro _ _ _ _ _ _ _ _ act
  exact False.elim (act.elim fun i _ => missing i.val i.property.symm)

end QIso.LayerBill

