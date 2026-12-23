import Quasigroup.JointRelabelField
import Quasigroup.JointClassical

/-! A linear-type witness is needed only as a proposition. The representation used later is over the actual commuting field and may use any basis of the resulting module. -/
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


def LinearType (R : Subgroup Q.Marginal) : Prop :=
  ∃ (K : Type v) (_ : Field K) (_ : Module K Q.X), Over K R ∧ ContainsSL K R

def evaluation (R : Subgroup Q.Marginal) : Module (commuting R) Q.X :=
  Module.compHom Q.X (commuting R).val.toRingHom

variable (pos : 0 < Q.a) (irr : ¬ Reducible (Q.preimage R) p Q.X)

theorem intrinsic :
    letI := commuting.field pos irr
    letI := evaluation R
    Over (commuting R) R :=
  fun g h a x => (a.property ⟨g,h⟩ x).symm

include pos in
theorem characteristic : CharP (commuting R) p := by
  letI : Nontrivial Q.X := Module.finrank_pos_iff.mp pos
  exact CharP.of_ringHom_of_ne_zero (algebraMap (ZMod p) (commuting R)) p
    (Fact.out : p.Prime).ne_zero

theorem LinearType.derived (A : Q.Anchor) (h : LinearType A.R) : A.ContainsDerived := by
  obtain ⟨K,fieldK,act,e,a⟩ := h
  exact A.special_linear e (contains_special a)

abbrev Index (K X : Type v) [Field K] [AddCommGroup X] [Module K X] :=
  ULift.{v} (Fin (finrank K X))

def coordinates (K X : Type v) [Field K] [AddCommGroup X] [Module K X] [Finite X] :
    X ≃ₗ[K] (Index K X → K) :=
  letI : FiniteDimensional K X := Module.Finite.of_finite
  ((finBasis K X).reindex Equiv.ulift.symm).equivFun

theorem card_index (K X : Type v) [Field K] [AddCommGroup X] [Module K X] :
    Fintype.card (Index K X) = finrank K X := by
  simp [Index]

theorem LinearType.full (h : LinearType R) (f : Q.Fits m) (high : 20*m ≤ k)
    (large : p^(k-5*m) < Nat.card R) {I : Type v} [Fintype I] [DecidableEq I] :
    letI := commuting.field pos irr
    letI := evaluation R
    ∀ d : Q.X ≃ₗ[commuting R] (I → commuting R), Full ((intrinsic pos irr).matrices d) := by
  letI := commuting.field pos irr
  letI := evaluation R
  intro d
  obtain ⟨K,fieldK,act,e,a⟩ := h
  letI : FiniteDimensional K Q.X := Module.Finite.of_finite
  have many := enough e f high large
  let b := coordinates K Q.X
  letI : Nontrivial (Index K Q.X) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [card_index]; omega)
  let u := e.identification (I := Index K Q.X) pos b a
  exact change_full e u (fun _ _ => rfl) d a (intrinsic pos irr)

end Invariants

end QIso.Tensor.Problem
