import Quasigroup.SocleAut
import Supplement.Primitive.Degree

/-!
# Orders and degrees in bits

All bounds are uniform in the number of factors. The charge for
permuting them is kept separate from the charge for a local image.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Primitive
open Subgroup Equiv Diagonal Factors Overlap
universe u v
variable {G T : Type u} [Group G] [Group T] {n r : ℕ}

def lg (n : ℕ) := Real.logb 2 n
def budget (n : ℕ) := (1+lg n)*lg n

theorem monotone {a b : ℕ} (ha : 0 < a) (h : a ≤ b) : lg a ≤ lg b :=
  Real.logb_le_logb_of_le (by norm_num) (Nat.cast_pos.mpr ha) (Nat.cast_le.mpr h)

theorem lg_mul {a b : ℕ} (p : 0 < a) (q : 0 < b) : lg (a*b) = lg a + lg b := by
  unfold lg
  rw [Nat.cast_mul,Real.logb_mul (by positivity) (by positivity)]

theorem lg_pow (a r : ℕ) : lg (a^r) = r*lg a := by
  unfold lg
  rw [Nat.cast_pow,Real.logb_pow]

theorem power_cost {a b : ℕ} (ha : 0 < a) (h : a^r ≤ b) :
    r*lg a ≤ lg b := by
  rw [←lg_pow]
  exact monotone (pow_pos ha r) h

theorem floor_bits {k : ℕ} (h : 2^k ≤ n) : (k:ℝ) ≤ lg n := by
  have t := power_cost (by decide : 0 < 2) h
  rwa [show lg 2 = 1 by simp [lg],mul_one] at t

theorem one_bit (h : 2 ≤ n) : 1 ≤ lg n := by
  simpa using floor_bits (k := 1) (by simpa)

theorem four_bits (h : 25 ≤ n) : 4 ≤ lg n := by
  simpa using floor_bits (k := 4) (n := n) (by omega)

theorem perm_cost (r : ℕ) : lg r.factorial ≤ (r:ℝ)*(r-1)/2 := by
  induction r with
  | zero => simp [lg]
  | succ r ih =>
    have h := monotone (Nat.succ_pos r) (Nat.lt_two_pow_self (n := r))
    rw [lg_pow,show lg 2 = 1 by simp [lg],mul_one] at h
    rw [Nat.factorial_succ,lg_mul (Nat.succ_pos _) (Nat.factorial_pos _),Nat.cast_succ]
    linarith

theorem count [Finite G] [Finite T] (h : Nat.card G ≤ r.factorial * Nat.card T ^ r) :
    bits G ≤ (r:ℝ)*(r-1)/2 + r*bits T := by
  have t := monotone Nat.card_pos h
  rw [lg_mul (Nat.factorial_pos _) (pow_pos Nat.card_pos _),lg_pow] at t
  exact t.trans (add_le_add_right (perm_cost r) _)

end QIso.Supplement.Primitive
