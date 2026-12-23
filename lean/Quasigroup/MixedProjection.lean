import Quasigroup.MixedBlocks
import Quasigroup.BlockLeaves

/-! A single-position equation is a genuine affine equation on the
actual fixing subgroup with target projected after translation. -/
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

variable [DistribMulAction G M] (f : Maps G C D M) (S : List G)
    (i : Block D U) (fix : ∀ g ∈ groupOf S, f.right g • i = i)

include h z fix in
theorem stays : InvariantUnder (groupOf S) (slot i) :=
  (fixedMaps f i fix).keeps (block_left h z i) (block_right i)

theorem fixed_proj (g : groupOf S) (x : M) :
    letI := Section.subAction (stays h z f S i fix)
    z.proj i (g.val • x) = g • z.proj i x := by
  letI := Section.subAction (stays h z f S i fix)
  apply Subtype.ext
  have e := move_proj h z f g.val x i
  rw [fix _ g.property] at e
  exact e

variable (P : Patch G M) (w : M)

def projected :
    letI := Section.subAction (stays h z f S i fix)
    Patch (groupOf S) (slot i) := by
  letI := Section.subAction (stays h z f S i fix)
  refine Patch.fromFunction (fun g => z.proj i (P.error g.val)) ?_
  intro x y
  dsimp only
  rw [Subgroup.coe_mul,P.cocycle,map_add,fixed_proj h z f S i fix]

theorem projected_eq (u : G) (g : groupOf S) :
    letI := f.indexAction (Block D U)
    letI := Section.subAction (stays h z f S i fix)
    (readings h z f).test P w i (u*g.val) ↔
      (projected h z f S i fix P).error g = z.proj i (P.reset u w) := by
  letI := f.indexAction (Block D U)
  letI := Section.subAction (stays h z f S i fix)
  rw [(readings h z f).reset P w u g.val i (fix g.val g.property),projected,Patch.fromFunction_value]
  change _ ∈ (z.proj i).ker ↔ _
  rw [AddMonoidHom.mem_ker,map_sub,sub_eq_zero]

end QIso.Mixed
