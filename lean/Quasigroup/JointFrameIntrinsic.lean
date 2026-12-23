import Quasigroup.JointFrameRename
import Quasigroup.JointIntrinsicField

/-! Existential coordinates suffice. Compute the commuting field from the original slot, and only in the completeness proof identify it with the field of the witness. -/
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

omit [Field K] [Module K Q.X] in
include f x hi in
theorem FormType.intrinsic (h : FormType A.R) :
    letI := commuting.field x.pos r.simple
    letI := evaluation A.R
    ∃ U : Model (commuting A.R) Q.X, Standard A.R U := by
  letI := commuting.field x.pos r.simple
  letI := evaluation A.R
  obtain ⟨E,fieldE,act,finite,U,a⟩ := h
  let D := Polar.recover U
  letI : FiniteDimensional E D.W := Module.Finite.of_finite
  have many := pairs_left (b := D.b) A a.linear f hi r.large
    (D.few.trans (show 4 ≤ 6 by decide))
  have l := (model_layout U D).roots a (by omega)
  let e := l.identification a.linear x.pos r.simple many
  exact ⟨_,standard_rename U e (fun _ _ => rfl) a⟩

omit [Field K] [Module K Q.X] in
include f x hi in
theorem FormType.contains (h : FormType A.R) : A.ContainsDerived := by
  let t := A.ready x f (by omega)
  letI := commuting.field x.pos t.simple
  letI := evaluation A.R
  obtain ⟨U,a⟩ := h.intrinsic A f x hi t
  exact a.contains

end Frames

end QIso.Tensor.Problem
