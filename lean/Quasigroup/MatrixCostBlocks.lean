import Quasigroup.MatrixCostCompare
import Quasigroup.MixedOrbit

/-! Meter the actual calls at fixed blocks and compare both weighted traversals with the block reserve. Each block may spend strictly less than its allowance. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.MatrixCost
open Short Schreier Glue Gluing Tensor Mixed
universe u v w r t
variable {G : Type u} [Group G] {C : Type w} [Group C]
  {D : Type r} [Group D] {M : Type v} [AddCommGroup M]
  [DistribMulAction C M] [DistribMulAction D M] [DistribMulAction G M]
  {p N n b c : ℕ}
set_option maxHeartbeats 1610000
set_option synthInstance.maxHeartbeats 159000
set_option synthInstance.maxSize 10400

open Soluble.Linear Family
variable [Finite M] {U : AddSubgroup M} (h : Actions C D M p N)
    (z : OrbitSum (additiveRep D M) U) {child : ∀ i : Block D U, BlockProgram.{u} h z i}
    (fee : ∀ i : Block D U, letI := Section.subAction (block_left h z i)
                           letI := Section.subAction (block_right i)
                           Invoice (child i) b)

def single [Finite G] (x : Input G) (f : Maps G C D M) (P : Patch G M) (w : M)
    (t : G) (S : List G) (i : Block D U) : Bill (budget N (width U)) b := by
  letI := f.indexAction (Block D U)
  by_cases fix : ∀ g ∈ groupOf S, g • i = i
  · let l := block_left h z i
    let r := block_right i
    let k := stays h z f S i fix
    letI := Section.subAction l
    letI := Section.subAction r
    letI := Section.subAction k
    let m := (fixedMaps f i fix).part l r k
    let a := fee i _ (x.localize S) m (projected h z f S i fix P) (z.proj i (P.reset t w))
    have same : width (slot i) = width U := congrArg (Nat.log 2) (block_order i)
    exact a.reserve ((child i _ (x.localize S) m
      (projected h z f S i fix P) (z.proj i (P.reset t w))).within.trans_eq
      (congrArg (budget N) same))
  exact Bill.empty _ _

def blocks [IsSolvable D] : Invoice (Mixed.orbit h z child) b := by
  intro J _ _ _ x f P w
  letI := f.indexAction (Block D U)
  let r := readings h z f
  let atom := singleBlock h z child x f P w
  exact gather (r.atom P w atom) (single h z fee x f P w)
    x.member 1 x.gens (Finset.univ : Finset (Block D U)).toList

end QIso.MatrixCost

