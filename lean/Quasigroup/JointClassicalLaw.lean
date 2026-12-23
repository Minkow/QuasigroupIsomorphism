import Quasigroup.JointFrameScan
import Quasigroup.JointMatchTest
import Quasigroup.JointCopySolver

/-! The one-slot hypothesis is now purely structural. It asserts existence on the original module, with no coordinates or recognition procedures as inputs. -/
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

def ClassicalLaw (p m k : ℕ) [Fact p.Prime] : Prop :=
  ∀ (Q : Problem.{u,v,w} p), Q.Fits m → Q.Base k →
    ∃ A : Q.Anchor, LinearType A.R ∨ FormType A.R

namespace ClassicalLaw
variable (law : ClassicalLaw.{u,v,w} p m k) (high : 40*m ≤ k) {Q}
  (f : Q.Fits m) (a : Q.Base k)
include law high f a

theorem sufficient : Q.Criterion := by
  obtain ⟨A,d⟩ := law Q f a
  exact ⟨A,fun n => (d.resolve_left n).contains A f a high⟩

theorem for_computed (A : Q.Anchor) (n : ¬ LinearType A.R) : FormType A.R := by
  obtain ⟨B,d⟩ := law Q f a
  rw [B.unique A a f (by omega)] at d
  exact d.resolve_left n

def decoder :
    FormDecoder.{u,v,w} p m k 4 where
  high := by omega
  cost := by decide
  theory _ t b := law.sufficient high t b
  read _ t b A r S _ n := readForm A S t b high r (law.for_computed high t b A n)

end ClassicalLaw

end QIso.Tensor.Problem
