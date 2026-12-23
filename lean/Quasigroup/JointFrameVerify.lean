import Quasigroup.JointFrameIntrinsic
import Quasigroup.JointFrameRequests
import Quasigroup.JointFramePreservation

/-! A successful table check supplies the actual active subgroup and slots. Completeness requires the commutator inclusion, while soundness only uses the finite tests. -/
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

namespace Frames
open Invariants Parabolic Parabolic.Side Signed
variable {K : Type v} [Field K] [Module K Q.X]
set_option maxHeartbeats 620000
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 125000

open Polar
variable (O : Model K Q.X)
variable (A : Q.Anchor) (f : Q.Fits m) (x : Q.Base k) (hi : 40*m ≤ k)
  (r : A.Ready m k)
variable [Finite K] (S : Twins.Generators A.R)

def verify :=
  let C := Polar.recover O
  fixedTest O S && inspectRoots C.b S O.s

include hi f r in
theorem success (a : Standard A.R O) : verify O A S = true := by
  let C := Polar.recover O
  letI : FiniteDimensional K C.W := Module.Finite.of_finite
  have many := pairs_left (b := C.b) A a.linear f hi r.large (C.few.trans (by decide))
  apply Bool.and_eq_true_iff.mpr
  exact ⟨(fixedTest_iff O S).mpr ⟨a.fixes,a.quadratic⟩,
    (inspectRoots_iff C.b S O.s).mpr ((model_layout O C).roots a (by omega))⟩

theorem verified (h : verify O A S = true) :
    let C := Polar.recover O
    Preserves C.b A.R O.s C.L ∧ Roots C.b A.R O.s := by
  let C := Polar.recover O
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
  have t := ((fixedTest_iff O S).mp a).1
  refine ⟨⟨C.zero,C.reg,fun g x y => ?_⟩,(inspectRoots_iff C.b S O.s).mp b⟩
  rw [←(model_layout O C).formula]
  exact t g.val g.property x y

variable [Module (ZMod p) K] [CharP K p]
def accept (e : Over K A.R) (ok : verify O A S = true)
    (f : Q.Fits m) (hi : 40*m ≤ k) (r : A.Ready m k) : A.Active m 4 := by
  let C := Polar.recover O
  letI : FiniteDimensional K C.W := Module.Finite.of_finite
  have t := verified O A S ok
  exact activate A e t.1 t.2 f hi r.large (C.few.trans (by decide)) C.few

end Frames

end QIso.Tensor.Problem
