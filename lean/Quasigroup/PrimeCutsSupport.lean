import Quasigroup.PrimeCutsAxis

/-! Construct the support input from two rank inequalities. The position bound is independent of both the order of the ambient group and the number of field elements. -/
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

theorem slots_linear (k : ℕ) : ⌊168*(k:ℝ)⌋₊ ≤ arity k := by
  rw [← Nat.cast_ofNat (n := 168) (R := ℝ), ←Nat.cast_mul,Nat.floor_natCast]
  exact (Nat.mul_le_mul_right k (by decide : 168 ≤ 26880)).trans (Nat.le_add_right _ 8)

theorem slots_form (k : ℕ) : ⌊26880*(k:ℝ)+8⌋₊ ≤ arity k := by
  have t : 26880*(k:ℝ)+8 = (arity k : ℝ) := by unfold arity; push_cast; rfl
  rw [t,Nat.floor_natCast]

theorem supports (big : 27000*(1+2*k) ≤ A.rank) (t : h ≤ k*A.rank) :
    ∃ F : ExplicitPosition.Factor.{u,u,u} A.group (axis A) (2^h), F.slots ≤ arity k := by
  have idx := field_index A k h t
  have hr : (27000:ℝ)*(1+2*k) ≤ A.rank := by exact_mod_cast big
  have pos : 0 ≤ (k:ℝ) := Nat.cast_nonneg _
  cases A with
  | linear e =>
    let N := Fin (slots (finrank K X))
    have card : Fintype.card N = (Axes.linear e).rank := Fintype.card_fin _
    have r : 200*(1+(k:ℝ)) ≤ Fintype.card N := by rw [card]; linarith
    have i : Real.logb (Nat.card K) (↑(2^h:ℕ)) ≤ (k:ℝ) * Fintype.card N := by
      rw [card]; push_cast; exact idx
    exact ⟨Linear.factor K N pos r i,slots_linear k⟩
  | split O s C =>
    let N := Fin (pairs (finrank K X))
    have card : Fintype.card N = (Axes.split O s C).rank := Fintype.card_fin _
    have d : Forms.Range N K k (2^h) := by
      refine ⟨pos,by rwa [card],?_⟩
      rw [card]; push_cast
      have s0 := Nat.cast_nonneg (α := ℝ) (Axes.split O s C).rank
      exact idx.trans (mul_le_mul_of_nonneg_left (by linarith) pos)
    exact ⟨Forms.factor (Hyperbolic.elementaryGroup O.s N) rfl d,slots_form k⟩

theorem uniform_support (u : l ≤ 2*A.rank + 10)
    (big : 2*(27000*(1+2*k))+10 ≤ l) (lim : h ≤ k*((l-10)/2)) :
    ∃ F : ExplicitPosition.Factor.{u,u,u} A.group (axis A) (2^h), F.slots ≤ arity k :=
  supports A (by omega) (lim.trans (Nat.mul_le_mul_left _ (by omega)))

end QIso.PrimeCuts

