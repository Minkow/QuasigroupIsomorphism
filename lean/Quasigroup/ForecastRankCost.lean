import Quasigroup.ForecastDetection

/-! Even a brute force rank test fits here. Count every temporary label, ordered tuple, and coefficient word checked on an observation passing the size guard. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Forecast
open Finset Filter Fourier
open Cluster.Paper Numbering.Paper
universe u v w s t i j
variable {T d r k g u q m l e N : ℕ}
variable {η : ℝ}
variable {W x c b : ℕ}
variable {p M : ℕ}

theorem name_count (h : Config T d η) (q : Form) :
    price T d q+1 ≤ 2*T*Cluster.Paper.rows d := by
  apply le_trans _ h.valid.wide.input_count
  cases q
  · exact le_rfl
  rw [grid_price,panelNames,names,show 2*T*side d=T*(2*side d) by ring]
  have y := h.valid.fit.trans (Nat.le_add_right (Cluster.Paper.rows d) (width T))
  exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ y) _) _

theorem rank_length (h : Config T d η) (q : Form) (z : W ≤ T) :
    4*W*(price T d q+1)+1 ≤ (Cluster.Paper.rows d)^4 := by
  let t := Cluster.Paper.rows d
  have a : T ≤ t := h.valid.wide.below
  have y : 9 ≤ t := by
    have u : 1 ≤ T^11 := Nat.pow_pos (by have r := h.window.types; omega)
    have v : 32*T^11 ≤ t := h.valid.wide.long
    omega
  calc
    _ ≤ 4*t*(2*t*t)+1 := Nat.add_le_add_right (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (z.trans a)) ((name_count h q).trans (by gcongr))) _
    _ = 8*t^3+1 := by ring
    _ ≤ 9*t^3 := by have u : 1 ≤ t^3 := Nat.pow_pos (by omega); omega
    _ ≤ t*t^3 := Nat.mul_le_mul_right _ y
    _ = _ := by change _ = t^4; ring

theorem trials (h : Config T d η) (q : Form) (z : W ≤ T) (u : 0 < W)
    (e : p ≤ 2^T) (v : N ≤ 2^(d*price T d q)) (g : M^T < 2^d)
    (c : m ≤ 4*W*(price T d q+1)+1) :
    N*M^m*p^m ≤ 2^(3*d*Cluster.Paper.rows d^4) := by
  have b := rank_length h q z
  have j := c.trans b
  have y := (Nat.le_mul_of_pos_left (price T d q+1)
    (show 0 < 4*W by positivity)).trans (Nat.le_of_succ_le b)
  have a : M ≤ 2^d := (Nat.le_self_pow (by omega : T ≠ 0) M).trans g.le
  have w : p ≤ 2^d := e.trans (Nat.pow_le_pow_right (by decide) h.upper)
  apply (Nat.mul_le_mul (Nat.mul_le_mul v (Nat.pow_le_pow_left a _))
    (Nat.pow_le_pow_left w _)).trans
  rw [← pow_mul,← pow_add,← pow_add,← Nat.left_distrib,← Nat.left_distrib,
    show 3*d*Cluster.Paper.rows d^4=d*(3*Cluster.Paper.rows d^4) by ring]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega))

end QIso.Forecast

