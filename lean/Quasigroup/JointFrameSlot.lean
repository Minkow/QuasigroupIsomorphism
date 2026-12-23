import Quasigroup.JointFrameBlock

/-! The restricted action is a signed axis. Projecting only after the fixed complement has been recorded supplies the slot maps on the original space. -/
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

def Roots (b : Q.X ≃ₗ[K] V I K × W) (R : Subgroup Q.Marginal) (s : Shape K) :=
  ∀ d e i j, i ≠ j → ∀ x : K, ∃ g : R,
    ∀ z : Q.X, b (g.val.val z) = (push s d i (atom e j x) (b z).1,(b z).2)

variable (roots : Roots b R s)
include h roots in
theorem Preserves.full :
    letI := h.action
    HasRoots (⟨⊤,inferInstance,h.faithful,h.form⟩ : Component s I (keep R b)) true Set.univ := by
  letI := h.action
  intro d e _ i _ j _ ij x
  obtain ⟨g,t⟩ := roots d e i j ij x
  have m : g ∈ keep R b := by
    intro y
    apply b.injective
    rw [t,endback,map_zero]
  refine ⟨⟨g,m⟩,trivial,AddMonoidHom.ext fun z => ?_⟩
  change read b g z = _
  rw [read,t,Frames.back]

variable [Finite K] [Module (ZMod p) K] [CharP K p]
  (many : 15 ≤ Fintype.card I) (small : halfRank p I K ≤ m)

def axis : Twins.Axis.{v,v} p (keep R b) m where
  I := I
  K := K
  shape := s
  form := true
  action := h.action
  faithful := h.faithful
  iso := h.form
  roots := h.full roots
  half z := by contradiction
  size := many
  bound := small

def discarded (b : Q.X ≃ₗ[K] V I K × W) :=
  (tail b).toAddMonoidHom.range.toZModSubmodule p

def slot : Twins.Slot (axis h roots many small)
    (Q.Marginal.subtype.comp (R.subtype.comp (keep R b).subtype)) where
  E := discarded b
  fixed g _ m := by
    obtain ⟨y,rfl⟩ := m
    exact g.property y
  fn := (front b).toAddMonoidHom
  cover x := by
    refine ⟨(b x).1,(Submodule.Quotient.eq _).mpr ?_⟩
    refine ⟨-(b x).2,?_⟩
    change tail b (-(b x).2) = front b (b x).1 - x
    rw [map_neg,eq_sub_iff_add_eq]
    exact (neg_add_eq_iff_eq_add.mpr ((sum b x).symm.trans (add_comm ..)))
  law g z := congrArg _ (h.returns g z)

end Frames

end QIso.Tensor.Problem
