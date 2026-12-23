import Quasigroup.MiddleRange

/-! Compute the last length before crossing by bounded search over the natural numbers. The strict inequality gives a uniform energy range at every earlier length. -/
set_option autoImplicit false
namespace QIso.Middle
open Finset
universe u v w i t
variable {W g a b j k s d l m p r : ℕ}
open Forecast Energy
variable {η ζ : ℝ} {X : Type u} [AddCommGroup X] [DecidableEq X] [Fintype X]
  {Y : Type v} [AddCommGroup Y] [DecidableEq Y] [Fintype Y]
  (A : Finset X) {B : Finset X} (h : Conditions W g d η)
variable (u : Band A W g d η) (order : Fintype.card X ≤ 2^d)

def stop (W g : ℕ) := Nat.findGreatest
  (fun i => 2^level W g 6*A.card^i < Fintype.card X) W

structure At (W g s : ℕ) : Prop where
  pos : 1 ≤ s
  top : s+1 ≤ W
  before : 2^level W g 6*A.card^s < Fintype.card X
  after : Fintype.card X ≤ 2^level W g 6*A.card^(s+1)

include h u order in
omit [AddCommGroup X] [DecidableEq X] in
theorem stops : At A W g (stop A W g) := by
  let P := fun i => 2^level W g 6*A.card^i < Fintype.card X
  have v : P 1 := by
    dsimp only [P]
    rw [pow_one]
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
      (h.monotone (by decide : 6 ≤ 13)))).trans_lt u.2
  have c : Fintype.card X ≤ 2^level W g 6*A.card^W :=
    order.trans ((ceiling A h u.1).trans (Nat.le_mul_of_pos_left _ (by positivity)))
  have a : 1 ≤ stop A W g := Nat.le_findGreatest h.one v
  have b : P (stop A W g) := Nat.findGreatest_spec h.one v
  have y : stop A W g ≤ W := Nat.findGreatest_le _
  have j : stop A W g < W := y.lt_of_ne (fun e => c.not_gt (e ▸ b : P W))
  exact ⟨a,j,b,not_lt.mp (Nat.findGreatest_is_greatest (P := P)
    (Nat.lt_succ_self _) j)⟩

variable {A}
omit [AddCommGroup X] [DecidableEq X] in
theorem At.finish (v : At A W g s) :
    (Fintype.card X:ℝ) ≤ (2:ℝ)^level W g 6*num A^(s+1) := by
  unfold num
  exact_mod_cast v.after

omit [AddCommGroup X] [DecidableEq X] in
theorem At.earlier (v : At A W g s) (t : A.Nonempty) (c : j < s+1)
    (few : B.card ≤ A.card^j) : 2^level W g 6*B.card < Fintype.card X :=
  (Nat.mul_le_mul_left _ (few.trans
    (Nat.pow_le_pow_right (card_pos.mpr t) (Nat.le_of_lt_succ c)))).trans_lt v.before

end QIso.Middle

