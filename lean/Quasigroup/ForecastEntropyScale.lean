import Quasigroup.ForecastDomain

/-! No entropy scale needs to be supplied for a spectral relation. Use the common square-free modulus and the actual group orders. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Forecast
open Finset Filter Fourier
open Cluster.Paper Numbering.Paper
universe u v w s t i j
variable {T d r k g u q m l e N : ℕ}
variable {η : ℝ}
open Assembly Energy
variable {A : Type s} [AddCommGroup A] [Fintype A]
  {I : Type v} [Fintype I] [DecidableEq I]
  {V : I → Type w} [∀ i, AddCommGroup (V i)] [∀ i, Fintype (V i)]
  (a : A ≃+ (∀ i, V i)) (p : I → ℕ)
  [∀ i, Fact (Nat.Prime (p i))] [∀ i, Module (ZMod (p i)) (V i)]
variable {n : ℕ} [NeZero n] [Module (ZMod n) A]
  (h : Config T d η) (modulus : n ≤ 2^T) (size : Fintype.card I ≤ T)
  (arity : ∀ i, Fintype.card (V i) ≤ 2^d)

include a h size arity in
theorem ambient (i : I) :
    Real.logb 2 (Fintype.card (A × (V i →+ ZMod (p i)))) ≤ 4*(d:ℝ)^2 := by
  have y := cards a size arity
  have v : Fintype.card (A × (V i →+ ZMod (p i))) ≤ 2^(4*d^2) := by
    rw [Fintype.card_prod]
    apply (Nat.mul_le_mul y ((output_count a p i).trans y)).trans
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by nlinarith [Nat.mul_le_mul_left d h.upper])
  have c := (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2)
      (Nat.cast_pos.mpr (Fintype.card_pos (α := A × (V i →+ ZMod (p i)))))).mpr
      (show (Fintype.card (A × (V i →+ ZMod (p i))):ℝ) ≤ 2^((4*d^2:ℕ):ℝ) by
        rw [Real.rpow_natCast]; exact_mod_cast v)
  push_cast at c
  exact c

def scale (a : A ≃+ (∀ i, V i)) (h : Config T d η) (modulus : n ≤ 2^T)
    (size : Fintype.card I ≤ T) (arity : ∀ i, Fintype.card (V i) ≤ 2^d)
    (i : I) : Scale (A × (V i →+ ZMod (p i))) where
  m := n
  positive := NeZero.pos n
  kills := kills a p i
  L := T
  nonzero := lt_of_lt_of_le (by decide : 0 < 2) h.window.types
  small := modulus
  n := 4*(d:ℝ)^2
  base := by
    have y : 1 ≤ (d:ℝ) := by exact_mod_cast h.positive
    nlinarith
  size := ambient a p h size arity i

end QIso.Forecast

