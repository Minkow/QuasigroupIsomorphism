import Quasigroup.NaturalSpecial
import Quasigroup.JointStarTest
import Quasigroup.JointIntrinsicField

/-! In any chosen basis the positive outcome supplies every special linear operator, including those outside the input marginal. -/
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

theorem Over.full_iff : Twins.Natural.Full (e.matrices b) ↔ ContainsSL K R := by
  refine ⟨fun full f det => ?_, fun a => a.full e b⟩
  have d : (LinearMap.toMatrix' (b.conj f)).det = 1 := by
    rw [LinearMap.det_toMatrix']
    exact (LinearMap.det_conj f b).trans det
  obtain ⟨g,h⟩ := full.contains _ _ d
  refine ⟨g,fun x => b.injective ?_⟩
  have u := e.law b g (b x)
  rwa [h,b.symm_apply_apply,LinearMap.toMatrix'_mulVec,LinearEquiv.conj_apply_apply,b.symm_apply_apply] at u

theorem Over.implies (full : Twins.Natural.Full (e.matrices b)) : LinearType R :=
  ⟨K,‹_›,‹_›,e,(e.full_iff b).mp full⟩

end Invariants

end QIso.Tensor.Problem
