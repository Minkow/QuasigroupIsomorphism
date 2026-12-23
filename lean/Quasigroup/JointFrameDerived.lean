import Quasigroup.JointFrameEnvelope
import Quasigroup.JointFrameActive

/-! Under the commutator hypothesis every split chart with the recorded refinement works. The spare index is required only in the proof. -/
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

variable {b} (h : ClassicalAction R B q)

structure Layout (b : Q.X ≃ₗ[K] V I K × W) (s : Shape K) (L : W → W → K)
    (B : Q.X → Q.X → K) (q : Q.X → K) : Prop where
  zero : ∀ y, L 0 y = 0
  reg : ∀ x, (∀ y, L x y = 0) → x = 0
  formula : B = block b s L
  split : q = 0 ∨ s.Skew ∧ ∃ u, q = quadratic b u

variable (t : Layout b s L B q)

include t
omit [DecidableEq I] in
include h in
theorem Layout.preserves : Preserves b R s L := by
  refine ⟨t.zero,t.reg,fun g x y => ?_⟩
  rw [←t.formula]
  exact h.fixes _ g.property x y

theorem Layout.allowed (d e : Side) {i j : I} (n : i ≠ j) (x : K) :
    Allowed (Q := Q) B q (motion b d e n x s) := by
  refine ⟨?_,?_⟩
  · rw [t.formula]
    exact motion_form b d e n x s L
  rcases t.split with rfl|⟨sk,u,rfl⟩
  · exact fun _ => rfl
  exact motion_quadratic b d e n x sk u

include h in
theorem Layout.roots (enough : 2 < Fintype.card I) : Roots b R s := by
  intro e f i j n y
  have a : 2 < (Set.univ : Set I).ncard := by simpa using enough
  obtain ⟨k,_,ki,kj⟩ := extra a n
  obtain ⟨x,rfl⟩ := reach s pos y
  obtain ⟨g,l⟩ := h.rich _ _ (t.allowed pos e ki x) (t.allowed (opp pos) f kj 1)
  refine ⟨g,fun z => ?_⟩
  rw [l,motion_comm b pos e n x s f ki kj,motion_eq]

end Frames

end QIso.Tensor.Problem
