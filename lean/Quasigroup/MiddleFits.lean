import Quasigroup.MiddleTarget
import Quasigroup.MiddleReturn

/-! The grid has enough addresses to pay for every temporary name. Each address pays only for the possible shifts and its first-letter choices. -/
noncomputable section
set_option autoImplicit false
namespace QIso.Middle
open Finset
universe u v w i t
variable {W g a b j k s d l m p r : ℕ}
open Forecast
variable {η ζ : ℝ} {M : ℝ}
namespace Width
variable {X : Type u} (A : Finset X)
  (h : Width W g)
include h

theorem grid_gap (v : s ≤ W) (e : 0 < p) (y : p ≤ 2^W) :
    dyadic (level W g 11) *
      (2*((2^g:ℕ):ℝ)^s*(2:ℝ)^(2*shifts W g))^3 < (1/2/p:ℝ)^(4*(side W g)^2) := by
  rw [mul_comm]
  have a := h.graph_gap v
  refine (strict (m := level W g 11) ?_ a).trans_le ?_
  · rw [pow_mul 2 _ 3,pow_add,pow_add,pow_one,pow_mul 2 g s]
    push_cast
    exact le_rfl
  rw [Forecast.power]
  refine pow_le_pow_left₀ (dyadic_pos _).le ?_ _
  have z : (p:ℝ) ≤ 2^W := by exact_mod_cast y
  rw [dyadic,← one_div,show (1/2/p:ℝ)=1/(2*p) by ring]
  apply one_div_le_one_div_of_le (by positivity)
  rw [pow_succ',mul_comm (2:ℝ) (p:ℝ),mul_comm (2:ℝ) ((2:ℝ)^W)]
  gcongr

theorem fit (v : s+1 ≤ W) (e : 0 < p) (y : p ≤ 2^W)
    (u : l ≤ g) (inv : 1 ≤ η*W) (cost : (level W g 15:ℝ) ≤ η*d) :
    Summands.Fits p s (side W g) l d (shifts W g) (2^g) (dyadic (level W g 11)) η := by
  refine ⟨h.side_pos,?_,?_,?_,(dyadic_pos _).le,h.grid_gap v e y⟩
  · exact (Nat.cast_le.mpr ((top _ _).trans (h.monotone (by decide)))).trans cost
  · have f := h.names u
    have w : 0 < (W:ℝ) := Nat.cast_pos.mpr h.one
    apply le_of_mul_le_mul_left _ w
    rw [← Nat.cast_mul]
    refine (Nat.cast_le.mpr f).trans ?_
    linarith [mul_le_mul_of_nonneg_right inv
      (Nat.cast_nonneg (α := ℝ) ((side W g)^2))]
  · rw [← pow_add]
    apply le_trans _ (size cost h.per_cell)
    exact_mod_cast le_refl (2^(2*shifts W g+g):ℕ)

end Width

end QIso.Middle

