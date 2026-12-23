import Quasigroup.AxisHoldAlign

/-! Charge the loss in field bits. The logarithm in the small-index theorem cancels the bit cost of a field element on the lost coordinates. -/
noncomputable section
set_option autoImplicit false
open scoped Classical Matrix
namespace QIso.AxisHold
open Matrix Glue.Frame Module AxisFrame SmallIndex
universe u v w t s
variable {K : Type v} [Field K] {I : Type w} [Fintype I] [DecidableEq I]
    {N : Type t} [Fintype N] [DecidableEq N] {J : Type s} [Fintype J] [DecidableEq J]
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 14600
set_option synthInstance.maxHeartbeats 190000

variable {l d r b n y i s k : ℕ}

structure Ample (n l d r b : ℕ) : Prop where
  group : d ≤ b*n
  field : l ≤ 2^b
  space : 1000*b + 6*r ≤ n
  copies : 3 ≤ r

theorem field_bound (low : 2 ≤ l) (cap : l ≤ 2^b) :
    ∃ y : ℕ, 1 ≤ y ∧ y ≤ b ∧ 2^y ≤ l ∧ l ≤ 2^(2*y) := by
  let y := Nat.log 2 l
  have a : 1 ≤ y := Nat.le_log_of_pow_le (by decide) (by simpa using low)
  have h : 2^y ≤ l := Nat.pow_log_le_self _ (by omega)
  refine ⟨y,a,(Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (h.trans cap),h,?_⟩
  exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) l).le.trans
    (Nat.pow_le_pow_right (by decide) (by omega))

theorem index_bound (low : 2 ≤ l) (hy : 1 ≤ y) (power : 2^y ≤ l)
    (cap : i ≤ 2^d) (pos : 0 < i) (group : d ≤ b*n) :
    Real.logb l i ≤ (b:ℝ)/y*n := by
  have e : i^y ≤ l^d := by
    refine (Nat.pow_le_pow_left cap y).trans ?_
    rw [←pow_mul,mul_comm,pow_mul]
    exact Nat.pow_le_pow_left power d
  have a : (1:ℝ) < l := by exact_mod_cast (show 1 < l by omega)
  have m := (Real.logb_le_logb a (by positivity : (0:ℝ) < (i:ℝ)^y)
    (by positivity : (0:ℝ) < (l:ℝ)^d)).mpr (by exact_mod_cast e)
  rw [Real.logb_pow,Real.logb_pow,Real.logb_self_eq_one a,mul_one] at m
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
  exact m.trans (by exact_mod_cast group)

theorem price (loss : y*s ≤ 168*b) (upper : l ≤ 2^(2*y)) (small : y ≤ b)
    (few : k ≤ 5) : l ^ (k*(2*s+2*k)) ≤ 2^(3600*b) := by
  refine (Nat.pow_le_pow_left upper _).trans ?_
  rw [←pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  calc
    _ ≤ 2*y * (5*(2*s+2*5)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul few (Nat.add_le_add_left (Nat.mul_le_mul_left _ few) _))
    _ ≤ 3600*b := by nlinarith [Nat.zero_le b]

end QIso.AxisHold

