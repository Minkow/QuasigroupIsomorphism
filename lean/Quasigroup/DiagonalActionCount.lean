import Quasigroup.DiagonalActionTransversal

/-! All determinant classes together fit into the initial target quota. This calculation only uses the number of types and the prime bound. -/
noncomputable section
set_option autoImplicit false
open scoped Classical Matrix
namespace QIso.DiagonalAction
open Matrix Carry Wiring Wiring.Copies Finset
universe u v w t z
variable (B : Axis.{u}) {I : Type v} (A : I → Axis.{u}) {X : Type w}
  {d T W a n m : ℕ} {η ζ : ℝ}
variable [Fintype I]
open Numbering.Paper

def classes := (univ : Finset (Delta A))

theorem class_count (size : Bound A W d n η) :
    (classes A).card ≤ 2^(W*Fintype.card I) := by
  rw [classes,card_univ,Fintype.card_pi,pow_mul]
  conv_rhs => rw [← card_univ,← prod_const]
  refine prod_le_prod' fun i _ => ?_
  have e := Fintype.card_le_of_injective Units.val
    (Units.val_injective (α := ZMod (A i).p))
  rw [ZMod.card] at e
  exact e.trans (size i).1

theorem class_quota (q : Panel.Range W T d η ζ)
    (len : Fintype.card I * 2 * (a+1) ≤ T) (size : Bound A W d n η) :
    (classes A).card ≤ 2^(prefixBits T/2) := by
  have l : Fintype.card I ≤ T := by rw [mul_add] at len; omega
  have w : 0 < W := Nat.pos_of_ne_zero (by
    intro e
    have t := q.height
    rw [e,pow_zero] at t
    omega)
  have t := w.trans_le q.width
  refine (class_count A size).trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    ((Nat.mul_le_mul q.width l).trans ?_))
  have r := Nat.pow_le_pow_right t (by decide : 2 ≤ 20)
  rw [prefixBits,mul_pow,← pow_two]
  omega

end QIso.DiagonalAction

