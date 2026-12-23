import Quasigroup.NameBoardPlay

/-! Keep the weight of the actual board computation with its projected, translated answer. -/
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

structure Shot (G : Type u) (n c : ℕ) (ε : ℝ) where
  state : State G
  weight : ℕ
  paid : (weight : ℝ) ≤ fee n c ε

def zero (G : Type u) (n c : ℕ) (ε : ℝ) : Shot G n c ε :=
  ⟨none,0,by simp only [Nat.cast_zero,fee]; positivity⟩

def ask (r : G) (S : List G) (b : Board (groupOf S)) (cap : b.degree ≤ limit n ε) :
    Shot G n c ε :=
  let t := a.subplay w law S b cap
  ⟨Records.shift r (Sims.push (groupOf S).subtype t.receipt.answer),t.weight,t.paid⟩

theorem ask_iff (r : G) (S : List G) (b : Board (groupOf S))
    (cap : b.degree ≤ limit n ε) (P : G → Prop)
    (eq : ∀ g : groupOf S, b.Match g ↔ P (r*g.val)) :
    (reply (ask a w law r S b cap).state).Correct
      (fun g => g ∈ coset r (groupOf S) ∧ P g) := by
  let t := a.subplay w law S b cap
  have h : (reply t.receipt.answer).Correct (fun g => P (r*g.val)) :=
    fun g => (eq g).symm.trans (t.correct g)
  have u := Sims.push_subtype t.receipt.answer (fun g => P (r*g)) h
  intro g
  rw [ask,Records.shift_eq]
  simpa only [mul_inv_cancel_left] using u (r⁻¹*g)

end QIso.NameBoard

