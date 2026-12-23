import Quasigroup.SimpleSize

/-! Elementary estimates for small degrees and logarithmic order. The endpoint 24 includes the exceptional actions. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Factors.Maroti
open Equiv Subgroup Finset Diagonal
universe u v
variable {G : Type u} [Group G] [Finite G] {n r m : ℕ}

theorem square_power (h : 4 ≤ r) : r^2 ≤ 2^r := by
  induction r, h using Nat.le_induction with
  | base => decide
  | succ t ht ih =>
    rw [pow_succ 2]
    nlinarith

theorem squares (hn : 25 ≤ n) (h : 2^r ≤ n) : r^2 ≤ n ∧ 4*r ≤ n := by
  by_cases large : 4 ≤ r
  · have v := (square_power large).trans h
    exact ⟨v,by nlinarith⟩
  · constructor <;> nlinarith

theorem binary {k : ℕ} (h : Nat.card G ≤ 2^k) : bits G ≤ (k:ℝ) := by
  have e := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
    (Nat.cast_pos.mpr Nat.card_pos) (show (Nat.card G:ℝ) ≤ 2^k by exact_mod_cast h)
  rwa [Real.logb_pow,Real.logb_self_eq_one (by norm_num),mul_one] at e

theorem tiny_factorial (h : n ≤ 24) : n.factorial ≤ 2^(4*(n-1)) := by
  have all : ∀ k : Fin 25, k.val.factorial ≤ 2^(4*(k.val-1)) := by decide
  exact all ⟨n,by omega⟩

theorem tiny (h : n ≤ 24) (pos : 1 ≤ n) (cap : Nat.card G ≤ n.factorial) :
    permWeight.total G ≤ 4*((n:ℝ)-1) := by
  refine ((perm_bits G).trans (binary (cap.trans (tiny_factorial h)))).trans ?_
  rw [Nat.cast_mul,Nat.cast_sub pos]
  norm_num

theorem polylog (h : 25 ≤ n) :
    (1 + Real.logb 2 n)*Real.logb 2 n ≤ 2*(n:ℝ) := by
  let k := Nat.log 2 n
  have hk : 4 ≤ k := Nat.le_log_of_pow_le (by decide) (show 2^4 ≤ n by omega)
  have sq := (squares h (Nat.pow_log_le_self 2 (by omega : n ≠ 0))).1
  have b : (1+(k+1))*(k+1) ≤ 2*n := by
    change k^2 ≤ n at sq
    nlinarith
  have pos : (1:ℝ) ≤ n := by exact_mod_cast show 1 ≤ n by omega
  have lo := Real.logb_nonneg (by norm_num : (1:ℝ) < 2) pos
  have hi := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
    (zero_lt_one.trans_le pos) (show (n:ℝ) ≤ 2^(k+1) by
      exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le)
  rw [Real.logb_pow,Real.logb_self_eq_one (by norm_num),mul_one] at hi
  refine (mul_le_mul (add_le_add (le_refl (1:ℝ)) hi) hi lo (by positivity)).trans ?_
  exact_mod_cast b

end QIso.Factors.Maroti

