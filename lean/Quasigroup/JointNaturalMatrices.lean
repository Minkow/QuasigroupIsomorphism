import Quasigroup.JointFieldRank
import Quasigroup.NaturalAxis

/-! Pass from a scalar field and a basis to an actual faithful matrix representation. A basis can be chosen after the third derived group has been computed. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Tensor.Problem
open Gluing Gluing.Patch Short Module
attribute [local instance] diagonal
universe u v w t i
variable {p : ℕ} [Fact p.Prime] {m L : ℕ} (Q : Problem.{u,v,w} p)

open Subgroup CyclicScan Moving
variable {k c : ℕ}

open Separation

variable {Q} {R : Subgroup Q.Marginal} {H : Subgroup Q.Marginal}
local notation "Lin" => Module.End

namespace Invariants
variable {K : Type v} [Field K] [Module K Q.X] (e : Over K R)

open Matrix
open scoped Matrix
variable {I : Type v} [Fintype I] [DecidableEq I] (b : Q.X ≃ₗ[K] (I → K))

def ContainsSL (K : Type v) [Field K] [Module K Q.X] (R : Subgroup Q.Marginal) :=
  ∀ f : Lin K Q.X, LinearMap.det f = 1 → ∃ g : R, ∀ x, f x = g.val.val x

def Over.matrices : R →* Matrix I I K :=
  LinearMap.toMatrixAlgEquiv'.toMonoidHom.comp ((b.conjRingEquiv.toMonoidHom).comp e.representation)

theorem Over.law (g : R) (v : I → K) :
    e.matrices b g *ᵥ v = b (g.val.val (b.symm v)) :=
  LinearMap.toMatrix'_mulVec (b.conj (e.representation g)) v

theorem Over.injective : Function.Injective (e.matrices b) := by
  intro g h z
  apply Subtype.ext
  apply Subtype.ext
  apply AddEquiv.ext
  intro x
  apply b.injective
  have t := congrArg (fun a : Matrix I I K => a *ᵥ b x) z
  dsimp only at t
  rwa [law,law,b.symm_apply_apply] at t

theorem ContainsSL.full (a : ContainsSL K R) : Twins.Natural.Full (e.matrices b) := by
  intro i j n c
  let L := transvection i j c
  let t := b.symm.toLinearMap.comp ((Matrix.toLin' L).comp b.toLinearMap)
  have det : LinearMap.det t = 1 := by
    have d : LinearMap.det t = LinearMap.det (Matrix.toLin' L) :=
      LinearMap.det_conj (Matrix.toLin' L) b.symm
    rw [d,← LinearMap.det_toMatrix',LinearMap.toMatrix'_toLin']
    exact det_transvection_of_ne _ _ n c
  obtain ⟨g,u⟩ := a t det
  refine ⟨g,ext_of_mulVec_single (fun k => ?_)⟩
  rw [e.law,← u]
  change b (b.symm (L *ᵥ b (b.symm (Pi.single k 1)))) = L *ᵥ Pi.single k 1
  rw [b.apply_symm_apply,b.apply_symm_apply]

theorem contains_special (a : ContainsSL K R) (g : Q.Marginal) (s : Special K g) : g ∈ R := by
  obtain ⟨f,u,d⟩ := s
  obtain ⟨h,t⟩ := a f d
  have eq : h.val = g := Subtype.ext (AddEquiv.ext fun x => (t x).symm.trans (u x))
  exact eq ▸ h.property

end Invariants

end QIso.Tensor.Problem
