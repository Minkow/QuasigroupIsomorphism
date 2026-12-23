import Quasigroup.NameBoardShot
import Mathlib.Algebra.Group.Pointwise.Finset.Scalar

/-! One subset transporter is a binary coloring of the underlying positions. The target is pulled back by the current coset representative. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.NameBoard
open Equiv Short Schreier Glue Carry KnownBoard Clifford PrimeCuts Tensor.Problem Shifts
universe u v w t
variable {G : Type u} [Group G] {n c : ℕ} {ε : ℝ}
set_option maxHeartbeats 4600000
set_option synthInstance.maxSize 17500
set_option synthInstance.maxHeartbeats 350000
open Factors AxisLift
variable {l : List Axis.{u}}
variable [Finite G] (a : Model G l n) (w : Ready n c ε) (law : Laws.{u} c)
variable {X : Type u} [MulAction G X]

open scoped Pointwise
variable [Fintype X] (cap : Nat.card X ≤ limit n ε)
    {C : Type v} [DecidableEq C]

def paint (r : G) (S : List G) (f h : X → C) : Shot G n c ε :=
  ask a w law r S (Board.number f (fun x => h (r • x)) (groupOf S)) cap

theorem paint_ok (r : G) (S : List G) (f h : X → C) :
    (reply (paint a w law cap r S f h).state).Correct (fun g =>
      g ∈ coset r (groupOf S) ∧ ∀ x, f x = h (g • x)) := by
  apply ask_iff
  intro g
  rw [Board.equal]
  simp only [mul_smul]
  rfl

variable [DecidableEq X]
def single (r : G) (S : List G) (A B : Finset X) : Shot G n c ε :=
  paint a w law cap r S (fun x => decide (x ∈ A)) (fun x => decide (x ∈ B))

theorem single_ok (r : G) (S : List G) (A B : Finset X) :
    (reply (single a w law cap r S A B).state).Correct (Records.point r S A B).accepts := by
  intro g
  rw [single,←paint_ok]
  change (_ ∧ g • A = B) ↔ _
  rw [Finset.smul_finset_def,←Records.maps_iff]
  simp [Records.Maps]

end QIso.NameBoard

