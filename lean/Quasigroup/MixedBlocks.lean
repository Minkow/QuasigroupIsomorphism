import Quasigroup.MixedParts
import Quasigroup.OrbitProjection

/-! The matrix action preserves every individual block. The soluble
permutation of blocks therefore describes the action of the whole source group. -/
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
abbrev Block (D : Type r) [Group D] [DistribMulAction D M] (U : AddSubgroup M) :=
  Family (additiveRep D M) U
variable [Finite M] {U : AddSubgroup M} (h : Actions C D M p N)
    (z : OrbitSum (additiveRep D M) U)

include z h in
theorem block_left (i : Block D U) : InvariantUnder C (slot i) :=
  h.invariant (z.preserves i)

include z h in
theorem left_proj (c : C) (x : M) (i : Block D U) :
    (z.proj i (c • x)).val = c • (z.proj i x).val :=
  z.coordinates (DistribMulAction.toAddMonoidHom M c) 1 (fun j => block_left h z j c) x i

variable [DistribMulAction G M] (f : Maps G C D M)

include f h in
theorem move_proj (g : G) (x : M) (i : Block D U) :
    (z.proj (f.right g • i) (g • x)).val = g • (z.proj i x).val := by
  rw [f.law,left_proj h z,f.law]
  exact congrArg (f.left g • ·) (z.translate (f.right g) x i)

def readings :
    letI := f.indexAction (Block D U)
    Readings G M (Block D U) := by
  letI := f.indexAction (Block D U)
  refine ⟨fun i => (z.proj i).ker,?_,?_⟩
  · intro x all
    apply z.parts.injective
    rw [map_zero]
    exact funext fun i => all i
  intro g i x m
  apply AddMonoidHom.mem_ker.mpr
  apply Subtype.ext
  have zero : z.proj i x = 0 := m
  change (z.proj (f.right g • i) (g • x)).val = 0
  rw [move_proj h z f,zero,AddSubgroup.coe_zero,smul_zero]

def stabilizes (i : Block D U) := MulAction.stabilizer D i

omit [Finite M] in
theorem block_right (i : Block D U) : InvariantUnder (stabilizes i) (slot i) := by
  intro d x m
  have a : d.val • x ∈ slot (d.val • i) :=
    moved (additiveRep D M) d.val m
  rw [show d.val • i = i from d.property] at a
  exact a

variable {S : List G} (i : Block D U)
    (fix : ∀ g ∈ groupOf S, f.right g • i = i)

def fixedMaps : Maps (groupOf S) C (stabilizes i) M where
  left := f.left.comp (groupOf S).subtype
  right := (f.right.comp (groupOf S).subtype).codRestrict (stabilizes i)
    (fun g => fix g.val g.property)
  law g := f.law g.val

end QIso.Mixed
