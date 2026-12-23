import Quasigroup.LayerBillGather
import Quasigroup.MatrixCostPart
import Quasigroup.CallCostOne

/-! The width of a section is bounded by the original permutation module, even when the coefficient field and position count grow. -/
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


variable {j : ℕ} (space : MatrixCost.Room p m j) (size : N ≤ 2^j) (hp : p ≤ 2^j)
set_option maxHeartbeats 4780000
set_option synthInstance.maxHeartbeats 362000

def simple {W : Type u} [AddCommGroup W] [DistribMulAction G W] [Finite W]
    (Q : Section G V W) (irr : Simple G W) :
    Detail (byLayer d quiet large pass T facts track σ cap R Q irr) (2^(22*j)) := by
  letI := Adic.perm σ (ZMod p)
  let S := R.trans Q
  have k := prime_killed σ S
  have h (i : ι) (e : p ≠ pn i) := (quiet i e).trans (on_section Q)
  intro L P w
  let y := MatrixCost.active d (local_to_global k irr d.chart h) h large (fun t => Q.word_zero (pass t))
    T facts track k ((permutation σ (ZMod p) cap).section_of S)
    (mono (Nat.log_mono_right Q.size)) L P w
  exact y.widen (MatrixCost.allowance space ((slot_count σ cap hp S).trans (slots_le size)))

variable (L : List G) (P : Patch (groupOf L) V) (w : V)

def inside :
    Bill (ledger d quiet large pass T facts track σ cap R L P w).sum (2^(22*j)) := by
  let ok := Sims.decides track.points track.ok
  let q := Calls.partition (source (extend T.keep)) (internal L) (T.check_ok d large) ok
    (T.limit d large) (internal_all L)
  exact combine ok (chain G V) (byLayer d quiet large pass T facts track σ cap R) q P w
    (fun Q h => simple d quiet large pass T facts track σ cap R space size hp Q h)

end QIso.LayerBill

