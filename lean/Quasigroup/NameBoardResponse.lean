import Quasigroup.NameBoardCharge
import Quasigroup.PartialTransport
import Quasigroup.KnownBoardOutput

/-! A short representative list can be returned after a union of branches. The amount includes every inner board call on every attempted branch. -/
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

structure Response (P : G → Prop) (n c : ℕ) (ε : ℝ) where
  state : State G
  spent : ℕ
  correct : (reply state).Correct P
  compact : KnownBoard.Compact n state
  paid : (spent:ℝ) ≤ budget n c ε

def finish {P : G → Prop} (s : State G) (weight : ℕ) (ok : (reply s).Correct P)
    (cost : (weight:ℝ) ≤ budget n c ε) : Response P n c ε := by
  refine ⟨Soluble.shrink a.member s,weight,fun g =>
    (ok g).trans (Soluble.shrink_eq a.yes s g).symm,?_,cost⟩
  intro g L e
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [pow_two,←Nat.mul_assoc]
  exact (Soluble.short_reply a.yes s e).trans (a.order w)

open scoped Pointwise
variable {X : Type u} [MulAction G X] [Fintype X] [DecidableEq X]
    (cap : Nat.card X ≤ limit n ε)
    (A B : List (Finset X)) (r : G) (S : List G)

def transport (left : A.length ≤ 2^(2*costLog n)) (right : B.length ≤ 2^(2*costLog n)) :
    Response (fun g => g ∈ coset r (groupOf S) ∧ Records.Maps A.toFinset B.toFinset g) n c ε :=
  let t := run a w law cap A B r S
  have h := family a w law cap A B r S left right
  finish a w t.run.answer t.total h.1 (t.fits w h.2.1)

theorem fee_le (w : Ready n c ε) : fee n c ε ≤ budget n c ε := by
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have := exponent_ge w.core.toWindow
  linarith

def filter {C : Type v} [DecidableEq C] (f h : X → C) :
    Response (fun g => g ∈ coset r (groupOf S) ∧ ∀ x, f x = h (g • x)) n c ε :=
  let t := paint a w law cap r S f h
  finish a w t.state t.weight (paint_ok a w law cap r S f h) (t.paid.trans (fee_le w))

end QIso.NameBoard

