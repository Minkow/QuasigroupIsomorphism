import Quasigroup.JointFramePolar
import Quasigroup.WittRelabel

/-! Moving to the computed scalar field changes neither the simultaneous isometries nor their commutators. -/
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
variable {F : Type v} [Field F] [Module F Q.X]
  (e : K ≃+* F) (same : ∀ (a : K) (x : Q.X), e a • x = a • x)

def forgetField (same : ∀ (a : K) (x : Q.X), e a • x = a • x)
    (f : Q.X ≃ₗ[F] Q.X) : Q.X ≃ₗ[K] Q.X where
  __ := f.toAddEquiv
  map_smul' a x := by
    change f (a • x) = a • f x
    rw [←same,map_smul,same]

theorem allowed_rename {f : Q.X ≃ₗ[F] Q.X}
    (t : Allowed (Q := Q) (pairingOf (Polar.rename e same O)) (Polar.rename e same O).q f) :
    Allowed (Q := Q) (pairingOf O) O.q (forgetField (Q := Q) e same f) :=
  ⟨fun x y => e.injective (t.1 x y),fun x => e.injective (t.2 x)⟩

theorem standard_rename (h : Standard R O) : Standard R (Polar.rename e same O) := by
  apply (standard_iff _).mpr
  refine ⟨?_,fun g hg x y => congrArg e (h.fixes g hg x y),
    fun g hg x => congrArg e (h.quadratic g hg x),?_⟩
  · intro g u c x
    obtain ⟨a,rfl⟩ := e.surjective c
    rw [same,same,h.linear _ u]
  intro f g a b
  obtain ⟨r,l⟩ := h.rich _ _ (allowed_rename O e same a) (allowed_rename O e same b)
  exact ⟨r,l⟩

end Frames

end QIso.Tensor.Problem
