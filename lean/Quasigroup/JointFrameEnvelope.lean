import Quasigroup.JointFrameMove
import Quasigroup.JointClassical

/-! The classical-group hypothesis can be stated using just two functions on the original module. It supplies the third derived step and allows a quadratic condition in addition to a pairing. -/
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
  {I : Type v} [Fintype I] [DecidableEq I] {W : Type v} [AddCommGroup W] [Module K W]
  (R : Subgroup Q.Marginal) (b : Q.X ≃ₗ[K] V I K × W)
set_option maxHeartbeats 620000
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 125000

variable {R} {s : Shape K} {L : W → W → K}

variable {B : Q.X → Q.X → K} {q : Q.X → K}

def Allowed (B : Q.X → Q.X → K) (q : Q.X → K) (f : Q.X ≃ₗ[K] Q.X) :=
  (∀ x y, B (f x) (f y) = B x y) ∧ (∀ x, q (f x) = q x)

structure ClassicalAction (R : Subgroup Q.Marginal) (B : Q.X → Q.X → K) (q : Q.X → K) : Prop where
  linear : Over K R
  bil : Pairing (Q := Q) B
  quad : Pairing (Q := Q) (polar (Q := Q) q)
  fixes : Keeps R B
  quadratic : Fixed R q
  rich : ∀ f g, Allowed (Q := Q) B q f → Allowed (Q := Q) B q g →
    ∃ a : R, ∀ x, a.val.val x = ⁅f,g⁆ x

variable (h : ClassicalAction R B q)
def asLinear (e : Over K R) (g : R) : Q.X ≃ₗ[K] Q.X where
  __ := g.val.val
  map_smul' := e _ g.property

variable [Module (ZMod p) K]

theorem ClassicalAction.permits (g : envelope R) :
    Allowed (Q := Q) B q (asLinear (extension h.linear) g) :=
  ⟨vector_pair g.property h.bil h.fixes,vector_quad g.property h.quad h.quadratic⟩

include h in
theorem ClassicalAction.contains : ⁅envelope R,envelope R⁆ ≤ R := by
  apply commutator_le.mpr
  intro x a y d
  obtain ⟨g,u⟩ := h.rich _ _ (h.permits ⟨x,a⟩) (h.permits ⟨y,d⟩)
  exact (show g.val = ⁅x,y⁆ from Subtype.ext (AddEquiv.ext u)) ▸ g.property

end Frames

end QIso.Tensor.Problem
