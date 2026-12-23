import Quasigroup.ForecastError

/-! Supply all the analytical inequalities from the group order, the image lower bound, and the integer thresholds. -/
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
variable {A : Type s} [AddCommGroup A] [Fintype A] {D : AddSubgroup (Form A)}
include h

theorem powers : T ≤ budget d ∧ budget d ≤ sparsity d ∧
    budget d + sparsity d ≤ rankCut d/2 := by
  have v := (prefix_estimate h.types).2.1.trans h.names
  have a := h.cost
  have b := h.rank
  omega

theorem maps (z : r ≤ 2*T) : T^3*r ≤ budget d :=
  (Nat.mul_le_mul_left _ z).trans ((prefix_estimate h.types).2.2.trans h.names)

theorem estimate (sz : m ≤ T) (z : r ≤ 2*T)
    (ord : Fintype.card D ≤ 2^(T^3*r)) (flip : transposeClosed D)
    (rank : IsLarge D (Assembly.radius (rankCut d))) :
    Sparse.Estimate D (m*rho d) (Assembly.radius (rankCut d))
      (1/(threshold d:ℝ)) (dyadic (cube d)) := by
  have a : Fintype.card D ≤ 2^budget d :=
    ord.trans (Nat.pow_le_pow_right (by decide) (maps h z))
  have b : m ≤ 2^budget d := (sz.trans (powers h).1).trans Nat.lt_two_pow_self.le
  have y : 1/(threshold d:ℝ) = dyadic (sparsity d) := by
    simp only [threshold,Nat.cast_pow,Nat.cast_ofNat,one_div,dyadic]
  rw [y]
  exact ⟨flip,rank,(dyadic_pos _).le,(dyadic_pos _).le,scale_nat a (powers h).2.2,
    skew_error h.rank,sum_error b a h.cost⟩

theorem count (s : m ≤ 2^budget d) (l : N ≤ 2^T) :
    m*(N*threshold d^2) ≤ 2^densityBits d := by
  apply (Nat.mul_le_mul s (Nat.mul_le_mul_right _ l)).trans
  rw [threshold,← pow_mul,← pow_add,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  obtain ⟨a,b,_⟩ := powers h
  have w := h.density
  omega

theorem final_error (s : m ≤ 2^budget d) :
    m*dyadic (single d) ≤ dyadic (finalBits d) := scale_nat s h.digits

end QIso.Forecast

