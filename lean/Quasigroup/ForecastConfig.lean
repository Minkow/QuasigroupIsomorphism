import Quasigroup.ForecastBits
import Quasigroup.ForecastPattern

/-! Combine all uniform bounds. The auxiliary allowance appears only in the exponent of the agreement loss. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Forecast
open Finset Filter Fourier
open Cluster.Paper Numbering.Paper
universe u v w s t i j
variable {T d r k g u q m l e N : ℕ}
variable {η : ℝ}

structure Config (T d : ℕ) (η : ℝ) : Prop where
  positive : 1 ≤ d
  upper : T ≤ d
  window : Window T d
  valid : Valid T d η
  fits : Fits T d (lengthCap η) η
  auxiliary : T ≤ allowance d
  spare : d+2 ≤ 2^allowance d
  loss : needed d (allowance d) ≤ densityBits d

theorem uniform :
    ∀ᶠ d : ℕ in atTop, ∀ T : ℕ, 2 ≤ T → (T:ℝ) ≤ (d:ℝ)^(0.000001:ℝ) →
      ∀ η : ℝ, 1 ≤ η*T → Config T d η := by
  filter_upwards [eventually_ge_atTop 1,window,valid,fits,bits,reserve] with d hd a b c j z
  intro T t w η h
  have v : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have y := w.trans (Real.rpow_le_rpow_of_exponent_le v (by norm_num : (0.000001:ℝ) ≤ 1))
  rw [Real.rpow_one] at y
  exact ⟨hd,by exact_mod_cast y,a T t w,b T t w η h,c T t w η h,
    Nat.le_floor w,j,(z _ (Nat.floor_le (by positivity))).2⟩

open Energy
variable {A : Type s} [AddCommGroup A] [Fintype A]
  {Y : Type t} [AddCommGroup Y] [Fintype Y] {S : Scale (A × Y)}
  {p : ℕ} [Fact p.Prime]

theorem margins (h : Config T d η) (m : p ≤ 2^T) (sq : Squarefree S.m)
    (sz : S.n ≤ 4*(d:ℝ)^2) (ex : S.L ≤ T) :
    Cluster.Margins S p (Fin (side d)) (2^densityBits d) (p^radius d)
      (width T) (tau d η) (rho d) := by
  have w := factor_bound sz h.spare (ex.trans h.auxiliary)
    (h.window.types.trans h.auxiliary)
  have z := m.trans (Nat.pow_le_pow_right (by decide) h.auxiliary)
  refine ⟨sq,by positivity,by unfold rho; positivity,by unfold tau; positivity,
    factor_lt m (Fact.out : p.Prime).pos h.valid.short,?_⟩
  push_cast
  exact enough z w h.loss

end QIso.Forecast

