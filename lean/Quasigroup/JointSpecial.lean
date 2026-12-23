import Quasigroup.JointEnvelopeValues
import Mathlib.LinearAlgebra.Determinant

/-! In an extension-field model every commutator of the envelope is special linear. The determinant is taken over that extension field. -/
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
variable {K : Type t} [Field K] [Module K Q.X]

def Special (K : Type t) [Field K] [Module K Q.X] (g : Q.Marginal) :=
  ∃ f : Lin K Q.X, (∀ x, f x = g.val x) ∧ LinearMap.det f = 1

namespace Over
variable (e : Over K R)

def representation : R →* Lin K Q.X where
  toFun r := {
    toFun := r.val.val
    map_add' := map_add r.val.val
    map_smul' := e _ r.property }
  map_one' := rfl
  map_mul' _ _ := rfl

def character : R →* Kˣ := (LinearMap.det.comp e.representation).toHomUnits

include e in
theorem special {x y : Q.Marginal} (m : x ∈ R) (n : y ∈ R) : Special K ⁅x,y⁆ := by
  let a : R := ⟨x,m⟩
  let b : R := ⟨y,n⟩
  have d : e.character ⁅a,b⁆ = 1 := by
    rw [map_commutatorElement,commutatorElement_eq_one_iff_mul_comm]
    exact mul_comm _ _
  exact ⟨e.representation ⁅a,b⁆,fun _ => rfl,congrArg Units.val d⟩

end Over

theorem special_envelope (e : Over K R)
    (full : ∀ g ∈ envelope R, Special K g → g ∈ R) :
    ⁅envelope R,envelope R⁆ ≤ R := by
  apply Subgroup.commutator_le.mpr
  intro x a y b
  exact full _ (commutator_le_self _ (commutator_mem_commutator a b))
    ((extension e).special a b)

end Invariants

end QIso.Tensor.Problem
