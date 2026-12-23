import Quasigroup.JointConstituentForms
import Quasigroup.JointConstituentLinear

/-! After transport the full group condition is expressed by commutators on the slot. No coordinates for the embedded copy are used by recognition. -/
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

include t in
theorem FormCopy.transport (h : FormCopy ρ) : Traditional R := by
  obtain ⟨F,d,r,v,B,q,l,a,w,c,z⟩ := h
  letI := e.module F
  let b := linearizeOver (Q := Q) F e
  have m (g : R) (x : Q.X) : b (g.val.val x) = ρ g (b x) := t g x
  refine ⟨F,d,e.module F,v,pull b B,q ∘ b,over ρ e t l,?_,?_,
    marked_transfer b B q c,?_⟩
  · intro g u x y
    change B (b (g.val x)) (b (g.val y)) = B (b x) (b y)
    rw [m ⟨g,u⟩,m ⟨g,u⟩,a]
  · intro g u x
    change q (b (g.val x)) = q (b x)
    rw [m ⟨g,u⟩,w]
  intro f g i j
  obtain ⟨s,n⟩ := z _ _ (forward_keeps b B q i) (forward_keeps b B q j)
  refine ⟨s,fun x => b.injective ?_⟩
  rw [m,n,←map_commutatorElement,forward_val]

end NaturalAction

end QIso.Tensor.Problem
