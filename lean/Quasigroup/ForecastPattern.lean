import Quasigroup.ForecastEstimate

/-! For a persistent prefix the color theorem can use one unit of prefix cost. The pattern bound then works simultaneously for every digit. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Forecast
open Finset Filter Fourier
open Cluster.Paper Numbering.Paper
universe u v w s t i j
variable {T d r k g u q m l e N : ℕ}
variable (h : Window T d)

open Predictor
variable {W : ℕ}

def colorBits (W x : ℕ) := 2*(1000*W^3)*x*(1+x+1)

include h
theorem side_positive : 0 < sideLen d := (Nat.zero_le _).trans_lt h.side

theorem colors (q : W ≤ T) (a : 1 ≤ m) (u : N ≤ 3*T*m) :
    colorBits W N ≤ budget d*m^2 := by
  have w : 0 < T*m := Nat.mul_pos (by have v := h.types; omega) a
  have f : 1+N+1 ≤ 5*(T*m) := by rw [mul_assoc] at u; omega
  calc
    _ ≤ 2*(1000*T^3)*(3*T*m)*(5*(T*m)) := by unfold colorBits; gcongr
    _ = 30000*T^5*m^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ ((prefix_estimate h.types).1.trans h.names)

theorem count_colors (q : W ≤ T) (u : N ≤ T) : colorBits W N ≤ budget d := by
  simpa using colors h q (by decide : 1 ≤ 1) (by omega : N ≤ 3*T*1)

theorem arities :
    3*T*sideLen d ≤ limitArity d ∧ 1 ≤ T ∧ T ≤ limitArity d := by
  have z := ((powers h).1.trans h.side.le)
  have r : 3*T*sideLen d ≤ limitArity d := by
    apply le_trans _ h.arity
    rw [sq,← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ z)
  have a := side_positive h
  exact ⟨r,by have y := h.types; omega,
    le_trans (by omega : T ≤ 3*T) ((Nat.le_mul_of_pos_right _ a).trans r)⟩

theorem missing (q : W ≤ T) : colorBits W (3*T*sideLen d) < sideLen d^3 := by
  apply (colors h q (side_positive h) le_rfl).trans_lt
  rw [show sideLen d ^ 3 = sideLen d * sideLen d ^ 2 by ring]
  exact Nat.mul_lt_mul_of_pos_right h.side (Nat.pow_pos (side_positive h))

variable {A : Type s} [AddCommGroup A] [Fintype A] {Y : Type w} (f : A → Y)

theorem few (q : W ≤ T) (bound :
    (univ.image (observe (I := Fin (sideLen d)) f)).card ≤ 2^colorBits W (3*T*sideLen d)) :
    Few (Fin (sideLen d)) f := by
  rw [Few,Fintype.card_fin]
  exact bound.trans_lt (Nat.pow_lt_pow_right (by decide) (missing h q))

end QIso.Forecast

