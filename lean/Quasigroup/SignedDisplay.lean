import Quasigroup.SignedSource
import Quasigroup.TensorStep

/-! Two slot modules independent of the tensor subquotient. Only the
quotients by pointwise fixed submodules require classical coordinates. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Signed
open Parabolic Parabolic.Side Detection Tensor Module Gluing
attribute [local instance] Tensor.diagonal
universe u v w r l i j t
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 650000
variable {p : ℕ} [Fact p.Prime] {m n : ℕ}
  {G : Type u} [Group G] {X : Type w} [AddCommGroup X] [DistribMulAction G X]
  {Y : Type r} [AddCommGroup Y] [DistribMulAction G Y]
  {M : Type t} [AddCommGroup M] [Module (ZMod p) M] [DistribMulAction G M]

structure FixedPart (p : ℕ) [Fact p.Prime] (G : Type u) [Group G]
    (X : Type w) [AddCommGroup X] [DistribMulAction G X] [Module (ZMod p) X] where
  E : Submodule (ZMod p) X
  fix : ∀ (g : G) x, x ∈ E → g • x = x

variable [Module (ZMod p) X] [Module (ZMod p) Y]

theorem FixedPart.stable (A : FixedPart p G X) : InvariantUnder G A.E.toAddSubgroup := by
  intro g x h
  rw [A.fix g _ h]
  exact h

structure Display (p : ℕ) [Fact p.Prime] (G : Type u) [Group G]
    (X : Type w) [AddCommGroup X] [DistribMulAction G X] [Module (ZMod p) X]
    (Y : Type r) [AddCommGroup Y] [DistribMulAction G Y] [Module (ZMod p) Y] (m : ℕ) where
  left : FixedPart p G X
  right : FixedPart p G Y
  model : letI := above left.E left.stable
          letI := above right.E right.stable
          Source.{u,v,w,r} p G (X ⧸ left.E) (Y ⧸ right.E) m

end QIso.Signed
