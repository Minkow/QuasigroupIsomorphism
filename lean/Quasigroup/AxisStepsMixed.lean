import Quasigroup.AxisStepsReturn

/-! The soluble right action is the original projection kernel. Its operator bound comes from the input positions and survives every section. The left group is the actual stable derived term. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisSteps
open Gluing Tensor Short Schreier Glue Subgroup
universe u v w
variable {G : Type u} [Group G] {V : Type u} [AddCommGroup V] [DistribMulAction G V]
    {X : Type w} [AddCommGroup X] [DistribMulAction G X]
    {D E : AddSubgroup V} {p n e b : ℕ}
set_option maxHeartbeats 775000

open Separation Cross
variable {K H : Subgroup G} [Fact p.Prime] (tor : ∀ v : V, p • v = 0) (simpV : Simple G V)

open SliceLift
variable {ι : Type u} {C : ι → Type u} [∀ i, Group (C i)] {π : G →* ∀ i, C i}
    {pn : ι → ℕ} {a : ℕ} [Finite G] [IsSolvable π.ker] [Finite V]
    (v : Chart π pn a b) (off : ∀ i, p ≠ pn i → component π a i ≤ (additiveRep G V).ker)
set_option maxHeartbeats 1120000

open Mixed Soluble.Linear
variable [Fintype ι] {I : Type u} [Finite I] (σ : G →* Equiv.Perm I)
    {N : ℕ} (bound : Nat.card I ≤ N)
    {Y : Type w} [MulAction G Y] [Finite Y] [DecidableEq Y] {U : List Y} {m : ℕ}
    (base : Sims.Base (⊤ : Subgroup G) U) (deg : Nat.card Y ≤ m)
set_option synthInstance.maxHeartbeats 165000
set_option synthInstance.maxSize 8192
variable (R : letI := Adic.perm σ (ZMod p); Section G (I → ZMod p) V)

def decomposition : Pair (finalPart G a) π.ker :=
  pairOf π (residue_full π v.full (perfect_pi v.perfect) a)

include tor simpV v off bound R in
theorem actions : Actions (finalPart G a) π.ker V p N := by
  letI := Adic.perm σ (ZMod p)
  refine ⟨on_module tor simpV v off,tor,?_⟩
  let t := ((permutation σ (ZMod p) bound).section_of R).pull π.ker.subtype
  exact t

def combine (oracle : MatrixSolver.{u,u,u} (finalPart G a) V) : Calls.Solver G V :=
  (decomposition v).solver (actions tor simpV v off σ bound R) base deg oracle

end QIso.AxisSteps

