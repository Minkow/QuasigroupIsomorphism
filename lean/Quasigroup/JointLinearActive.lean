import Quasigroup.JointActive
import Quasigroup.JointNaturalMatrices

/-! In a full natural linear slot the active subgroup is the entire normal group. The membership test is constant, and neither an index allowance nor an input list for a smaller group is needed. -/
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

namespace Anchor
open Invariants Twins.Natural
variable (A : Q.Anchor) {K : Type v} [Field K] [Module K Q.X]
  [Finite K] [Module (ZMod p) K] [CharP K p] (e : Over K A.R)
  {I : Type v} [Fintype I] [DecidableEq I] (b : Q.X ≃ₗ[K] (I → K))

open scoped Matrix
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 720000

abbrev naturalRep : (⊤ : Subgroup A.R) →* Matrix I I K := (e.matrices b).comp (⊤ : Subgroup A.R).subtype

omit [Finite K] [Module (ZMod p) K] [CharP K p] in
theorem natural_full (d : Full (e.matrices b)) : Full (A.naturalRep e b) := by
  intro i j n x
  obtain ⟨g,h⟩ := d i j n x
  exact ⟨⟨g,trivial⟩,h⟩

omit [Finite K] [Module (ZMod p) K] [CharP K p] in
theorem natural_faithful : Function.Injective (A.naturalRep e b) :=
  (e.injective b).comp (⊤ : Subgroup A.R).subtype_injective

def linearActive (d : Full (e.matrices b)) (many : 15 ≤ Fintype.card I) (f : Q.Fits m) :
    A.Active m c := by
  have bound := (half_eq b).le.trans f.1
  let ρ := A.naturalRep e b
  have inj := A.natural_faithful e b
  have root := A.natural_full e b d
  refine ⟨⊤,?_,fun _ => true,fun _ => iff_of_true rfl trivial,axis ρ inj root many bound,?_⟩
  · rw [Subgroup.index_top]
    exact Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  refine positive ρ inj root many bound _ b.symm.toAddEquiv ?_
  intro g v
  change b.symm (e.matrices b g.val *ᵥ v) = g.val.val.val (b.symm v)
  rw [e.law,b.symm_apply_apply]

theorem all_active (d : Full (e.matrices b)) (many : 15 ≤ Fintype.card I) (f : Q.Fits m) :
    (A.linearActive (c := c) e b d many f).U = ⊤ := rfl

end Anchor

end QIso.Tensor.Problem
