import Quasigroup.TrimTarget
import Quasigroup.ExplicitPositionForms

/-! Use each retained natural space as the axis for small-index point supports. Its prime and its cardinality are those of the actual retained coordinates. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.PrimeCuts
open Module Subgroup Tensor Tensor.Problem Clifford Isolation
universe u v w
variable {G : Type u} [Group G] {l a b c : ℕ}
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 900000

open Trim Carry Wiring ExplicitPosition
variable {K : Type u} [Field K] [Finite K] {X : Type u} [AddCommGroup X] [Module K X]
    {p n k h : ℕ} (A : Axes K X)

def axis : Axes K X → Axis.{u}
  | .linear _ => Linear.space K (Fin (slots (finrank K X)))
  | .split _ _ _ => Forms.space K (Fin (pairs (finrank K X)))

theorem prime [CharP K p] : (axis A).p = p := by
  cases A <;> exact ringChar.eq K p

theorem axis_size : Nat.card (axis A).V = Nat.card K ^ A.width := by
  cases A with
  | linear e => rw [axis,Linear.size,Fintype.card_fin]; rfl
  | split O s C => rw [axis,Forms.size,Fintype.card_fin]; rfl

def arity (k : ℕ) := 26880*k+8

theorem field_index (k h : ℕ) (lim : h ≤ k * A.rank) :
    Real.logb (Nat.card K) (2^h) ≤ (k:ℝ)*A.rank := by
  have u : 1 < Nat.card K := Finite.one_lt_card
  have q : 1 < (Nat.card K : ℝ) := by exact_mod_cast u
  have t : (2:ℕ)^h ≤ Nat.card K^(k*A.rank) :=
    (Nat.pow_le_pow_left u _).trans (Nat.pow_le_pow_right (by omega) lim)
  rw [Real.logb_le_iff_le_rpow q (by positivity),←Nat.cast_mul,Real.rpow_natCast]
  exact_mod_cast t

end QIso.PrimeCuts

