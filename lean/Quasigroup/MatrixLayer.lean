import Quasigroup.MatrixEmbedding

/-! The original matrix factor surjects from a subspace onto the new
factor, with equivariance for the embedded subgroup. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Mixed
open Short Schreier Glue Gluing Gluing.Calls Tensor
universe u v w r t
variable {J : Type w} [Group J] {C : Type w} [Group C]
  {M Y : Type v} [AddCommGroup M] [AddCommGroup Y]
  [DistribMulAction C M] [DistribMulAction J Y]
  {π : J →* C} {D E : AddSubgroup M} {n : ℕ}

variable (R : Within π M Y) (h : InvariantUnder C D) (k : InvariantUnder C E)
    (le : D ≤ E)

def factorSection :
    letI := DistribMulAction.compHom M π
    letI := Section.layerAct h k
    letI := Section.layerAct (R.image_stable (embeddingStable π h))
      (R.image_stable (embeddingStable π k))
    Within π (Section.Layer D E) (Section.Layer (R.image D) (R.image E)) := by
  letI := DistribMulAction.compHom M π
  letI := Section.layerAct h k
  letI := DistribMulAction.compHom (Section.Layer D E) π
  let d := R.image_stable (embeddingStable π h)
  let e := R.image_stable (embeddingStable π k)
  letI := Section.layerAct d e
  let T := onEmbedding π (Section.layer h k)
  let U := Section.layer d e
  refine R.induced T U ?_ ?_
  · change R.image (Section.layer h k).kernel ≤ (Section.layer d e).kernel
    rw [Section.kernel_eq h k le,Section.kernel_eq d e (R.image_mono le)]
  change (Section.layer d e).domain ≤ R.image (Section.layer h k).domain
  rw [Section.domain_eq,Section.domain_eq]

abbrev Piece (h : InvariantUnder C D) (k : InvariantUnder C E) :=
  letI := Section.layerAct h k
  Embedded C (Section.Layer D E)

def factorSolver [Finite Y] [Finite J] (x : Input J) (inj : Function.Injective π)
    (solve : Piece h k) :
    letI := DistribMulAction.compHom M π
    letI := Section.layerAct (R.image_stable (embeddingStable π h))
      (R.image_stable (embeddingStable π k))
    Solver J (Section.Layer (R.image D) (R.image E)) := by
  letI := DistribMulAction.compHom M π
  letI := Section.layerAct h k
  letI := Section.layerAct (R.image_stable (embeddingStable π h))
    (R.image_stable (embeddingStable π k))
  exact Embedded.factor solve x inj (factorSection R h k le)

end QIso.Mixed
