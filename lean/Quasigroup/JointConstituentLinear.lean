import Quasigroup.JointConstituents

/-! Transport the field structure and the determinant-one condition along the additive intertwiner. -/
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

def linearizeOver (K : Type v) [Field K] [Module K U] (e : Q.X ≃+ U) :
    letI := e.module K
    Q.X ≃ₗ[K] U := by
  letI := e.module K
  exact e.toLinearEquiv (fun _ _ => e.apply_symm_apply _)

include t in
theorem over (a : ∀ g (c : K) u, ρ g (c • u) = c • ρ g u) :
    letI := e.module K
    Over K R := by
  letI := e.module K
  let b := linearizeOver (Q := Q) K e
  intro g u c x
  apply b.injective
  have h (x : Q.X) : b (g.val x) = ρ ⟨g,u⟩ (b x) := t ⟨g,u⟩ _
  rw [h,map_smul b,map_smul b,h,a]

include t in
theorem LinearCopy.transport (h : LinearCopy ρ) : LinearType R := by
  obtain ⟨F,d,r,a,l⟩ := h
  letI := e.module F
  let b := linearizeOver (Q := Q) F e
  refine ⟨F,d,e.module F,over ρ e t a,fun v u => ?_⟩
  have det : LinearMap.det (b.conj v) = 1 := (LinearMap.det_conj v b).trans u
  obtain ⟨g,z⟩ := l _ det
  refine ⟨g,fun x => b.injective ?_⟩
  have j := z (b x)
  change b (v (b.symm (b x))) = _ at j
  rw [b.symm_apply_apply] at j
  exact j.trans (t g x).symm

end NaturalAction

end QIso.Tensor.Problem
