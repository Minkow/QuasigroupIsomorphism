import Supplement.Ranking.Power
import Supplement.Ranking.Joint
import Supplement.Grids.Cost

/-!
# The preprocessing charge at the original table order

The coefficient depends on the maximum arity and the length of the
coordinate list. It does not depend on the alphabet sizes. An equality
test on a component is a single operation in this account.
-/
noncomputable section
set_option autoImplicit false
namespace QIso.Supplement.Ranking
open AllOrders KnownBoard Colors
universe u v
variable {A : Type} [Fintype A] {n k : ℕ} (D : Cut k)

def overhead (k t : ℕ) : ℕ := (width k)^2 * (t+1) * 2^((2*k)^3)

def allowance (n t : ℕ) : ℝ := ((overhead k t : ℝ)+22)*D.bound n

theorem exponent_le (hn : 0 < n) :
    (2:ℝ)^(KnownBoard.exponent n Rebuilt.saving) ≤ D.bound n := by
  apply le_trans _ (D.large_bound hn)
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  exact le_mul_of_one_le_left (Cut.power_pos hn)
    (le_trans (by norm_num) Grids.two_le_coefficient)

theorem charge (hn : 0 < n) (hA : Nat.card A ≤ 3*n)
    {I : Type u} (r : I → ℕ) {C : I → Type v} [∀ i, DecidableEq (C i)]
    (is : List I) (all : ∀ i, i ∈ is) (f h : Tables A r C) :
    (work (join r is all f h k) : ℝ) ≤ overhead k is.length * D.bound n := by
  have p : (n:ℝ)^(2*k) ≤ (2:ℝ)^((2*k)^3)*D.bound n :=
    (polynomial (2*k) hn (by norm_num [Rebuilt.saving] : Rebuilt.saving ≤ 1/2)).trans
      (mul_le_mul_of_nonneg_left (exponent_le D hn) (by positivity))
  have b := Nat.cast_le (α := ℝ) |>.mpr (join_bound r is all f h k hn hA)
  refine b.trans ?_
  let c := width k ^ 2 * (is.length+1)
  change ((c * n^(2*k) : ℕ) : ℝ) ≤ ((c * 2^((2*k)^3) : ℕ) : ℝ) * D.bound n
  rw [Nat.cast_mul c,Nat.cast_pow,Nat.cast_mul c,Nat.cast_pow,Nat.cast_ofNat,mul_assoc]
  exact mul_le_mul_of_nonneg_left p (Nat.cast_nonneg c)

end QIso.Supplement.Ranking
