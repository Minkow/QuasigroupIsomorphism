import Quasigroup.FixedBase

/-! The small-line bound uses only repeated fresh copies of a single
line. Neither padding the contraction nor maximizing is needed. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Geometry.Rank
open Finset
universe u
variable {X : Type u} [DecidableEq X] [Fintype X] {R : Rank X}
    {S : Finset X} {b d C l : ℕ}

structure LineWeight (R : Rank X) (C d : ℕ) where
  m : ℕ
  positive : 0 < m
  w : Finset X → ℕ
  lower : ∀ S, S.card ≤ d → m ≤ w S
  upper : ∀ S, S.card ≤ d → w S ≤ C^(S.card+2)*m
  grow : ∀ S, S.card+2 ≤ d → ∀ x y, R.Apart S x y →
    (1+(R.lineLabels S x y).card)*w S ≤ w (insert x (insert y S))

namespace LineWeight
variable (W : R.LineWeight C d) (fresh : R.FreshPairs b d)
    (free : R.r S = S.card) (cap : S.card ≤ b) (line : R.Thick S l)
include W fresh free cap line

theorem power (k : ℕ) (size : b+2*k ≤ d) :
    ∃ E : Finset X, S ⊆ E ∧ E.card ≤ b+2*k ∧
      (1+(l+2))^k * W.m ≤ W.w E := by
  induction k with
  | zero => exact ⟨S,Subset.refl _,by omega,by rw [pow_zero,one_mul]; exact W.lower S (by omega)⟩
  | succ k ih =>
    obtain ⟨E,z,h,low⟩ := ih (by omega)
    have room : E.card+2 ≤ d := by omega
    obtain ⟨x,y,u,pair,fan⟩ := fresh S free cap l line E z room
    have width := pair.threshold.mp ⟨u,fan.transport z pair⟩
    have sub := (subset_insert y E).trans (subset_insert x _)
    have := card_insert_le y E
    have := card_insert_le x (insert y E)
    refine ⟨_,z.trans sub,by omega,?_⟩
    rw [pow_succ',mul_assoc]
    exact (Nat.mul_le_mul (Nat.add_le_add_left width 1) low).trans (W.grow _ room x y pair)

theorem line_bound (hc : 2 ≤ C) (size : b+2*(b+2) ≤ d) : l+2 < C^3 := by
  obtain ⟨E,_,len,bound⟩ := W.power fresh free cap line (b+2) size
  have high := (W.upper E (len.trans size)).trans (Nat.mul_le_mul_right W.m
    (Nat.pow_le_pow_right (by omega) (show E.card+2 ≤ 3*(b+2) by omega)))
  have upper := Nat.le_of_mul_le_mul_right (bound.trans high) W.positive
  rw [pow_mul] at upper
  have := (Nat.pow_le_pow_iff_left (by omega : b+2 ≠ 0)).mp upper
  omega

end LineWeight
end QIso.Geometry.Rank
