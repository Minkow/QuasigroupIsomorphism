import Quasigroup.JointAlignBase
import Quasigroup.JointNaturalMatrices

/-! A requested matrix need not already belong to the ambient group. Construct its candidate using one table, then compare as matrices. A failed lift cannot be accepted. -/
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

variable (S : Twins.Generators R)

def liftMatrix (M : Matrix I I K) : R :=
  (Q.slotTrack.down R).request S.list (fun x => b.symm (M *ᵥ b x))

theorem exact_matrix {M : Matrix I I K} {g : R} (eq : e.matrices b g = M) :
    liftMatrix b S M = g := by
  apply Track.realizes
  · rw [S.generate]
    trivial
  intro x
  change g.val.val x = b.symm (M *ᵥ b x)
  rw [←eq,e.law,b.symm_apply_apply,b.symm_apply_apply]

def checkMatrix (M : Matrix I I K) : Bool := decide (e.matrices b (liftMatrix b S M) = M)

theorem matrix_iff (M : Matrix I I K) :
    checkMatrix e b S M = true ↔ ∃ g, e.matrices b g = M := by
  rw [checkMatrix,decide_eq_true_eq]
  constructor
  · exact fun h => ⟨_,h⟩
  rintro ⟨g,h⟩
  rw [exact_matrix e b S h,h]

theorem matrix_table : ((Q.slotTrack.down R).siftTable S.list).length ≤ Q.a*p^Q.a :=
  Track.table_size _ _ Q.slot_short

end Invariants

end QIso.Tensor.Problem
