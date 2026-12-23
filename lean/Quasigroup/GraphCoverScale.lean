import Quasigroup.PanelWindow

/-! Use the original modulus for every prefix. The arity bound also supplies the entropy scale on a product with its last slot. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.GraphCover
open Finset Filter Fourier Energy Forecast
open Cluster.Paper Numbering.Paper
universe u v w i j t
variable {T W d p n k a b l r : ℕ} {η ζ : ℝ}

variable (h : Costs T d η) (sq : Squarefree n) (base : n ≤ 2^T)
variable {X : Type u} [AddCommGroup X] [Fintype X]
  (kills : ∀ x : X, n • x = 0) (size : Fintype.card X ≤ 2^(d*T))

def scale : Energy.Scale X where
  m := n
  positive := Nat.pos_of_ne_zero sq.ne_zero
  kills := kills
  L := T
  nonzero := lt_of_lt_of_le (by decide : 0 < 2) h.window.types
  small := base
  n := 4*(d:ℝ)^2
  base := by
    have y : 1 ≤ (d:ℝ) := by exact_mod_cast h.positive
    nlinarith
  size := by
    have b := size.trans (Nat.pow_le_pow_right (by decide)
      (show d*T ≤ 4*d^2 by nlinarith [Nat.mul_le_mul_left d h.upper]))
    have c := (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2)
      (Nat.cast_pos.mpr (Fintype.card_pos (α := X)))).mpr
      (show (Fintype.card X:ℝ) ≤ 2^((4*d^2:ℕ):ℝ) by
        rw [Real.rpow_natCast]; exact_mod_cast b)
    push_cast at c
    exact c

end QIso.GraphCover

