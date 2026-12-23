import Quasigroup.JointConstituents

/-! Transfer the deleted action in both directions. Richness uses surjectivity onto the marginal, including when the original group acts with a kernel. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Tensor.Problem
open Gluing Gluing.Patch Short Module
attribute [local instance] diagonal
universe u v w t i
variable {p : ℕ} [Fact p.Prime] {m n L : ℕ} (Q : Problem.{u,v,w} p)

open Subgroup CyclicScan Moving
variable {k c : ℕ}

open Separation

open Twins Invariants BlockTest
open scoped Matrix
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 720000

open Frames

namespace NaturalAction
variable {Q} {R : Subgroup Q.Marginal} (pos : 0 < Q.a)
  (irr : ¬ Reducible (Q.preimage R) p Q.X)

variable {U : Type v} [AddCommGroup U] (ρ : R →* AddAut U)
  {K : Type v} [Field K] [Module K U]
variable (e : Q.X ≃+ U) (t : ∀ g x, e (action R g x) = ρ g (e x))

variable [Module (ZMod p) U]

include t in
theorem AltCopy.transport (A : Q.Anchor) (d : A.R = R) (h : AltCopy ρ) :
    ¬ Anchor.NonDeleted.{u,v,w,v} A := by
  subst R
  letI := DistribMulAction.compHom U ρ
  obtain ⟨I,l,n,F,a,b⟩ := h
  let H := (e.symm.toAddMonoidHom.toZModLinearMap p).comp F
  have m (g : A.R) (x y : Deleted.Space p I) (v : F y = ρ g (F x)) :
      H y = action A.R g (H x) := by
    apply e.injective
    rw [t]
    change e (e.symm (F y)) = ρ g (e (e.symm (F x)))
    rw [e.apply_symm_apply,e.apply_symm_apply,v]
  intro k
  apply k I H
  · constructor
    · exact e.symm.surjective.comp a.onto
    · intro x z
      exact a.constant x (e.symm.injective (z.trans (map_zero e.symm).symm))
    intro g u
    let r : A.R := ⟨Q.singleMap g,u⟩
    obtain ⟨π,d⟩ := a.permutes r (mem_top _)
    refine ⟨π,fun x => ?_⟩
    obtain ⟨y,f,q⟩ := d x
    exact ⟨y,f,m r x y q⟩
  intro π sign
  obtain ⟨g,_,d⟩ := b π sign
  obtain ⟨z,hz⟩ := (SmallSlot.action Q.G Q.X).rangeRestrict_surjective g.val
  have j : Q.singleMap z = g.val := hz
  have i : z ∈ Q.preimage A.R := show Q.singleMap z ∈ A.R from j.symm ▸ g.property
  refine ⟨z,i,fun x => ?_⟩
  obtain ⟨y,v,c⟩ := d x
  refine ⟨y,v,?_⟩
  change H y = (Q.singleMap z).val (H x)
  rw [j]
  exact m g x y c

end NaturalAction

end QIso.Tensor.Problem
