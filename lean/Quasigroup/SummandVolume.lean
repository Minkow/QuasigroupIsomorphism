import Quasigroup.SummandPlan
import Quasigroup.ReturnInduction
import Quasigroup.SummandIndependent

/-! Pay for a partial cover from the lower bound on recorded words. The companion to a first summand lies in the preceding sum set plus the same shifts. -/
noncomputable section
set_option autoImplicit false
namespace QIso.Summands
open Finset Energy
universe u v w t
variable {X : Type u} [AddCommGroup X] [DecidableEq X] [Fintype X]
  {Y : Type v} [AddCommGroup Y] [DecidableEq Y] [Fintype Y]
  (A B : Finset X) (K : ℕ) (S : Finset X) (L : List X) {W l d p s r k j : ℕ}
open Returns
variable {b ρ τ δ η : ℝ} {m a : ℕ}
  (v : 1 ≤ s)
  (cost : Budget A K m b ρ τ (s+1))
  (u : Regular A K m b (s+1)) (low : Low A K (s+1) τ)
  (finish : (Fintype.card X:ℝ) ≤ (2:ℝ)^a*num A^(s+1))
  (cap : (2:ℝ)^a*2*m^(s+1) ≤ (2:ℝ)^k)

omit [Fintype X] in
theorem volume : num (plus S (sums L)) ≤ num S*2^L.length := by
  have y : (plus S (sums L)).card ≤ S.card*2^L.length := by
    refine (card_image_le (s := S ×ˢ sums L) (f := Energy.sums)).trans ?_
    rw [card_product]
    exact Nat.mul_le_mul_left _ (count L)
  unfold num
  exact_mod_cast y

include cost u low in
theorem product_volume :
    num A * num (plus (sumsAt A K s) (sums L)) ≤
      2*m^(s+1)*2^L.length*(Fintype.card X:ℝ) := by
  have y := last cost u low (Nat.succ_pos _)
  have c : num (sumsAt A K (s+1)) ≤ (Fintype.card X:ℝ) :=
    Nat.cast_le.mpr (card_le_univ _)
  have t := y.trans (mul_le_mul_of_nonneg_left c (by positivity))
  calc
    _ ≤ num A*(num A^s*2^L.length) := mul_le_mul_of_nonneg_left
      ((volume _ _).trans (mul_le_mul_of_nonneg_right (rough _ _ _) (by positivity))) (num_zero _)
    _ = num A^(s+1)*2^L.length := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right t (by positivity : 0 ≤ (2:ℝ)^L.length)).trans_eq
       (by ring)

include cost u low finish cap in
theorem required : Fintype.card X ≤ 2^k*(sumsAt A K (s+1)).card := by
  have t := finish.trans (mul_le_mul_of_nonneg_left (last cost u low (Nat.succ_pos _))
    (by positivity))
  rw [← mul_assoc,← mul_assoc] at t
  have z := t.trans (mul_le_mul_of_nonneg_right cap (num_zero _))
  unfold num at z
  exact_mod_cast z

include cost u low in
theorem graph_price (g : 0 ≤ δ) (e : power A ≤ δ*num A^3)
    (z : δ*(2*m^(s+1)*(2:ℝ)^L.length)^3 < (1/2/p:ℝ)^(4*r^2)) :
    power A * num (plus (sumsAt A K s) (sums L))^3 < target p r X := by
  let B := plus (sumsAt A K s) (sums L)
  have h := mul_le_mul_of_nonneg_right e (pow_nonneg (num_zero B) 3)
  rw [mul_assoc,← mul_pow] at h
  apply lt_of_le_of_lt (h.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_nonneg (num_zero _) (num_zero _)) (product_volume A K L cost u low) 3) g))
  rw [mul_pow,← mul_assoc]
  exact mul_lt_mul_of_pos_right z (pow_pos (Nat.cast_pos.mpr Fintype.card_pos) _)

end QIso.Summands

