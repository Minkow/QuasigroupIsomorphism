import Quasigroup.MixedProjection
import Quasigroup.MixedInvariant

/-! Projected calls on the block stabilizers and the polynomial
bound for the full recursion on block positions. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Mixed
open Short Schreier Glue Gluing Tensor Soluble.Linear
universe u v w r t
variable {G : Type u} [Group G] {M : Type v} [AddCommGroup M]
    {C : Type w} [Group C] {D : Type r} [Group D]
    [DistribMulAction C M] [DistribMulAction D M]
    {p a b N : ℕ}

open Family
variable [Finite M] {U : AddSubgroup M} (h : Actions C D M p N)
    (z : OrbitSum (additiveRep D M) U)

abbrev BlockProgram (i : Block D U) :=
  SubspaceProgram.{u} (block_left h z i) (block_right i) N

variable (child : ∀ i : Block D U, BlockProgram.{u} h z i)
    [DistribMulAction G M] [Finite G]

def singleBlock (x : Input G) (f : Maps G C D M) (P : Patch G M) (w : M) :
    letI := f.indexAction (Block D U)
    (readings h z f).Leaf P w (budget N (width U)) := by
  letI := f.indexAction (Block D U)
  intro t S i fix
  let l := block_left h z i
  let r := block_right i
  let k := stays h z f S i fix
  letI := Section.subAction l
  letI := Section.subAction r
  letI := Section.subAction k
  let m := (fixedMaps f i fix).part l r k
  let y := child i _ (x.localize S) m (projected h z f S i fix P) (z.proj i (P.reset t w))
  have same : width (slot i) = width U := congrArg (Nat.log 2) (block_order i)
  exact charged (y.widen (le_of_eq (congrArg (budget N) same))) (projected_eq h z f S i fix P w t)

variable [IsSolvable D]

def orbit : Program.{u,v,w,r} C D M N := by
  intro J _ _ _ x f P w
  letI := f.indexAction (Block D U)
  let r := readings h z f
  let atom := singleBlock h z child x f P w
  let result := r.onBlocks P w atom x (f.indices (Block D U) x.gens)
  exact result.widen (per_block (width_blocks z) Fintype.card_pos)

end QIso.Mixed
