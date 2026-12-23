import Quasigroup.ForecastScale

/-! Exact integer root rounding for the phase budget. No real-number comparison is executed by the decoder. -/
set_option autoImplicit false
namespace QIso.Correct
open Finset Forecast
universe u v w i j t
variable {m n r T d k : ℕ} 


theorem root_exists (d : ℕ) (h : n ≠ 0) : ∃ k : ℕ, d ≤ k^n := ⟨d,Nat.le_self_pow h d⟩

def root (d n : ℕ) (h : n ≠ 0) := Nat.find (root_exists d h)

theorem root_le (h : n ≠ 0) : root d n h ≤ k ↔ d ≤ k^n := by
  constructor
  · intro b
    exact (Nat.find_spec (root_exists d h)).trans (Nat.pow_le_pow_left b _)
  exact Nat.find_min' (root_exists d h)

theorem exact_root (d : ℕ) (h : n ≠ 0) : root d n h = ⌈(d:ℝ)^((n:ℝ)⁻¹)⌉₊ := by
  have t (k : ℕ) : root d n h ≤ k ↔ ⌈(d:ℝ)^((n:ℝ)⁻¹)⌉₊ ≤ k := by
    rw [root_le,Nat.ceil_le,Real.rpow_inv_le_iff_of_pos (by positivity) (by positivity)
      (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)),Real.rpow_natCast]
    norm_cast
  exact le_antisymm ((t _).mpr le_rfl) ((t _).mp le_rfl)

def slots (d : ℕ) := root d 25000 (by decide) + 1

theorem slots_eq (d : ℕ) : slots d = budget d + 1 := by
  rw [slots,exact_root,budget]
  norm_num

end QIso.Correct

