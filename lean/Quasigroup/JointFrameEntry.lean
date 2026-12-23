import Quasigroup.JointFrameDerived
import Quasigroup.JointIntrinsicScalars

/-! The product of two elementary differences isolates a single matrix entry of the hyperbolic summand, with zero contribution from the complement. -/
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

variable {b} (h : Preserves b R s L)

variable (roots : Roots b R s) (c : commuting R) {i j k : I} (x : Q.X)
include roots

theorem Roots.differs (d e : Side) (n : i ≠ j) (a : K) :
    ∃ g : R, ∀ z, g.val.val z - z = front b (diff s d i e j a (b z).1) := by
  obtain ⟨g,h⟩ := roots d e i j n a
  refine ⟨g,fun z => b.injective ?_⟩
  rw [map_sub,h,back]
  exact Prod.ext rfl (sub_self _)

theorem Roots.commutes (d e : Side) (n : i ≠ j) (a : K) :
    c.val (front b (diff s d i e j a (b x).1)) =
      front b (diff s d i e j a (b (c.val x)).1) := by
  obtain ⟨g,l⟩ := roots.differs d e n a
  rw [←l,←l,map_sub,c.property g]

theorem Roots.entry (n : i ≠ j) (u : i ≠ k) (v : j ≠ k) :
    c.val (front b (atom pos j (row pos k (b x).1))) =
      front b (atom pos j (row pos k (b (c.val x)).1)) := by
  let w := weight s neg 1
  have t := roots.commutes c (front b (diff s (opp pos) i neg k w (b x).1)) pos pos n 1
  rw [roots.commutes c x (opp pos) neg u w,back,back,crossed _ _ _ _ n u v,
    crossed _ _ _ _ n u v] at t
  simpa only [w,weight_invol,sign,one_mul] using t

end Frames

end QIso.Tensor.Problem
