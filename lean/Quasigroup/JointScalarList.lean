import Quasigroup.JointIntrinsicField
import Quasigroup.EliminationProbes

/-! The entire commuting field is the span of a list computed by linear elimination on the generators of the normal group. -/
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
open Twins.Natural
open scoped Matrix
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 720000


variable (S : Twins.Generators R)

def normalAction (R : Subgroup Q.Marginal) : DistribMulAction R Q.X :=
  DistribMulAction.compHom _ (Q.Marginal.subtype.comp R.subtype)

abbrev matrices (Q : Problem.{u,v,w} p) := Lin (ZMod p) Q.X
abbrev matrixDim (Q : Problem.{u,v,w} p) := finrank (ZMod p) (matrices Q)

def scalarList :=
  letI := normalAction R
  Elimination.probes S.list (finBasis (ZMod p) (matrices Q)).equivFun

theorem scalarList_length : (scalarList S).length = Q.a * Q.a := by
  letI := normalAction R
  rw [scalarList,Elimination.probe_count]
  exact finrank_linearMap (ZMod p) (ZMod p) Q.X Q.X

theorem scalarList_span (f : matrices Q) :
    f ∈ Submodule.span (ZMod p) {f | f ∈ scalarList S} ↔ f ∈ commuting R :=
  letI := normalAction R
  Elimination.complete S.list _ S.generate f

theorem scalarList_legal (f : matrices Q) (hf : f ∈ scalarList S) : f ∈ commuting R :=
  (scalarList_span S f).mp (Submodule.subset_span hf)

end Invariants

end QIso.Tensor.Problem
