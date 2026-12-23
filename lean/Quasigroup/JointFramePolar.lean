import Quasigroup.WittRecover
import Quasigroup.JointFrameScalars
import Quasigroup.JointFrameActive

/-! An intrinsic description on the original module. Biadditivity of the polarization and the required hyperbolic layout follow from the marked form. -/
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

def pairingOf (O : Model K Q.X) (x y : Q.X) := O.B y x

theorem bilinear : Pairing (Q := Q) (pairingOf O) :=
  ⟨fun x y z => O.B.add z x y,fun x y z => O.B.add_left y z x⟩

theorem polarization : Pairing (Q := Q) (polar (Q := Q) O.q) := by
  cases t : O.marked with
  | false =>
    rw [(O.plain t).1]
    constructor <;> intros <;> simp [polar]
  | true =>
    have e : polar (Q := Q) O.q = O.B.val := by
      funext x y
      rw [polar,(O.extra t).2.2]
      abel
    rw [e]
    exact ⟨O.B.add_left,O.B.add⟩

theorem model_layout {n : ℕ} (C : Polar.Chart O n) :
    Layout C.b O.s C.L (pairingOf (Q := Q) O) O.q := by
  refine ⟨C.zero,C.reg,funext fun x => funext (C.value x),?_⟩
  cases t : O.marked with
  | false => exact Or.inl (O.plain t).1
  | true => exact Or.inr ⟨(O.extra t).1,C.u,funext (C.mark t)⟩

abbrev Standard (R : Subgroup Q.Marginal) (O : Model K Q.X) :=
  ClassicalAction R (pairingOf O) O.q

def FormType (R : Subgroup Q.Marginal) : Prop :=
  ∃ (K : Type v) (_ : Field K) (_ : Module K Q.X) (_ : Finite K)
    (O : Model K Q.X), Standard R O

def Rich (R : Subgroup Q.Marginal) (O : Model K Q.X) :=
  ∀ f g, Allowed (Q := Q) (pairingOf O) O.q f → Allowed (Q := Q) (pairingOf O) O.q g →
    ∃ a : R, ∀ x, a.val.val x = ⁅f,g⁆ x

theorem standard_iff : Standard R O ↔
    Over K R ∧ Keeps R (pairingOf O) ∧ Fixed R O.q ∧ Rich R O :=
  ⟨fun t => ⟨t.linear,t.fixes,t.quadratic,t.rich⟩,
    fun ⟨a,b,c,d⟩ => ⟨a,bilinear O,polarization O,b,c,d⟩⟩

end Frames

end QIso.Tensor.Problem
