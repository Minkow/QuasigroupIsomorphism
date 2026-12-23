import Quasigroup.MiddleEnergy

/-! An energy violation has both log-order margins required by the entropy construction. The stronger gap is needed only at index zero. -/
set_option autoImplicit false
namespace QIso.Middle
open Finset
universe u v w i t
variable {W g a b j k s d l m p r : ℕ}
open Forecast Energy
variable {η ζ : ℝ} {X : Type u} [AddCommGroup X] [DecidableEq X] [Fintype X]
  {Y : Type v} [AddCommGroup Y] [DecidableEq Y] [Fintype Y]
  (A : Finset X) {B : Finset X} (h : Conditions W g d η)
open Returns
variable (u : Band A W g d η) (v : At A W g s)

def penalty (W k : ℕ) := 65536*W*k

structure Large (A : Finset X) (W g k d : ℕ) (η : ℝ) : Prop where
  positive : 1 ≤ k
  small : k ≤ level W g 11
  size : (2:ℝ)^(η*d) ≤ num A
  index : 2^(g+penalty W k)*A.card ≤ Fintype.card X
  energy : dyadic k * num A^3 ≤ Energy.power A

include h in
theorem budget (t : k ≤ level W g 11) : 2*(penalty W k:ℝ) ≤ η*d := by
  have a := h.pfr_large
  have y : penalty W k ≤ 65536*W*level W g 11 := Nat.mul_le_mul_left _ t
  have z : 2*penalty W k ≤ level W g 15 := by omega
  exact (show 2*(penalty W k:ℝ) ≤ level W g 15 by exact_mod_cast z).trans h.room

include h in
theorem room_first : g+penalty W (level W g 11) ≤ level W g 13 := by
  have e := h.capacity (by decide : 12 < 13) (by decide : 65537 ≤ 1048576)
  have r : penalty W (level W g 11) = 65536*level W g 12 := by
    rw [penalty,mul_assoc,times]
  have v := h.up 12
  omega

include h in
theorem room_later : g+penalty W (level W g 4) ≤ level W g 6 := by
  have e := h.pfr_small
  have v := h.capacity (by decide : 0 < 6) (by decide : 2 ≤ 1048576)
  rw [base] at v
  unfold penalty
  omega

include h u v in
theorem detected (q : detect A W g s = some j) :
    Large (atLength A g j) W g (loss W g j) d η := by
  obtain ⟨a,b,c⟩ := detect_some _ q
  refine ⟨?_,?_,u.1.trans (Nat.cast_le.mpr b),?_,c⟩
  · unfold loss
    split <;> exact h.pos _
  · unfold loss
    split
    · exact le_rfl
    exact h.monotone (by decide)
  rw [loss,atLength]
  split
  · exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
      (room_first h))).trans u.2.le
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
    (room_later h))).trans (v.earlier (live _ u.1) a (card_bound _ _ _)).le

end QIso.Middle

