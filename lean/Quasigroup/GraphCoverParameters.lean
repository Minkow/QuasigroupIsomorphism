import Quasigroup.PanelWindow

/-! Temporarily naming the entire prefix leaves one common threshold for every fiber, at every stage of the descent. The accumulated logarithmic loss fits in the original prefix budget. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.GraphCover
open Finset Filter Fourier Energy Forecast
open Cluster.Paper Numbering.Paper
universe u v w i j t
variable {T W d p n k a b l r : ℕ} {η ζ : ℝ}

def cut (W T : ℕ) := Palette.cutoff W (T+1)
def capacity (T : ℕ) := 2^(16*T^5)
def bits (W T : ℕ) := 1000*W^3*(T+2)

theorem cut_eq (W T : ℕ) : cut W T = 2^(bits W T) := rfl

theorem positive (W T : ℕ) : 1 ≤ (cut W T:ℝ) := by
  rw [cut_eq,Nat.cast_pow,Nat.cast_ofNat]
  exact one_le_pow₀ (by norm_num)

variable (h : Costs T d η) (w : W ≤ T)

include h in
theorem names : T+1 ≤ limitArity d := by
  have a := (powers h.window).1
  have y := h.window.side
  have z := h.window.arity
  have b := Nat.le_self_pow (by decide : 2 ≠ 0) (sideLen d)
  omega

include h w in
theorem loss : bits W T * T ≤ budget d := by
  have y := h.window.types
  refine le_trans ?_ ((prefix_estimate y).1.trans h.window.names)
  calc
    _ ≤ 1000*T^3*(2*T)*T := Nat.mul_le_mul_right _ (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left w _)) (by omega))
    _ = 2000*T^5 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by decide)

include h w in
theorem cut_le : cut W T ≤ 2^densityBits d := by
  rw [cut_eq]
  apply Nat.pow_le_pow_right (by decide)
  have u := (Nat.le_mul_of_pos_right (bits W T)
    (show 0 < T by have y := h.window.types; omega)).trans (loss h w)
  have b := (powers h.window).2.1
  have e := h.window.density
  omega

theorem cap (y : p ≤ 2^T) : p^width T ≤ capacity T := by
  refine (Nat.pow_le_pow_left y _).trans_eq ?_
  rw [← pow_mul,width,capacity,show T*(16*T^4)=16*T^5 by ring]

end QIso.GraphCover

