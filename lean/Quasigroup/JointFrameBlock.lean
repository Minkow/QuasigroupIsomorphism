import Quasigroup.JointFrameTail

/-! The pointwise stabilizer of the complement preserves the hyperbolic summand. Its restriction is faithful because the two summands span. -/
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

def block (s : Shape K) (L : W → W → K) (x y : Q.X) :=
  s.form (b x).1 (b y).1 + L (b x).2 (b y).2

structure Preserves (R : Subgroup Q.Marginal) (s : Shape K) (L : W → W → K) : Prop where
  zero : ∀ y, L 0 y = 0
  reg : ∀ x, (∀ y, L x y = 0) → x = 0
  fix : ∀ g : R, ∀ x y, block b s L (g.val.val x) (g.val.val y) = block b s L x y

def read (g : R) (v : V I K) := (b (g.val.val (front b v))).1

omit [DecidableEq I] in
theorem right_zero (s : Shape K) (z : V I K) : s.form z 0 = 0 := by
  have a := s.add_form z (0 : V I K) 0
  rw [zero_add] at a
  exact (left_eq_add.mp a)

variable {b} (h : Preserves b R s L)
omit [DecidableEq I]
include h

theorem Preserves.back (g : keep R b) (v : V I K) :
    b (g.val.val.val (front b v)) = (read b g.val v,0) := by
  refine Prod.ext ?_ ?_
  · rfl
  apply h.reg
  intro y
  have a := h.fix g.val (front b v) (tail b y)
  rw [g.property y,block,block,endback,Frames.back,right_zero,right_zero,h.zero,zero_add,
    zero_add] at a
  exact a

theorem Preserves.returns (g : keep R b) (v : V I K) :
    front b (read b g.val v) = g.val.val.val (front b v) :=
  b.injective ((Frames.back b _).trans (h.back g v).symm)

theorem Preserves.form (g : keep R b) (v w : V I K) :
    s.form (read b g.val v) (read b g.val w) = s.form v w := by
  have a := h.fix g.val (front b v) (front b w)
  rw [block,block,h.back,h.back,Frames.back,Frames.back] at a
  exact add_right_cancel a

def Preserves.action : DistribMulAction (keep R b) (V I K) where
  smul g := read b g.val
  smul_zero g := by change read b g.val 0 = 0; simp [read]
  smul_add g x y := by change read b g.val (x+y) = read b g.val x + read b g.val y; simp [read]
  one_smul v := congrArg Prod.fst (Frames.back b v)
  mul_smul g k v := by
    change read b (g.val*k.val) v = (b (g.val.val.val (front b (read b k.val v)))).1
    rw [h.returns k]
    rfl

theorem Preserves.faithful : letI := h.action
    Distinguishes (⊤ : Subgroup (keep R b)) (V I K) := by
  letI := h.action
  intro g _ t
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  apply AddEquiv.ext
  intro x
  change g.val.val.val x = x
  rw [←sum b x,map_add,←h.returns g,g.property,show read b g.val _ = _ from t _]

end Frames

end QIso.Tensor.Problem
