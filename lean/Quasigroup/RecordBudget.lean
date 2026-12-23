import Quasigroup.RecordCount
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Explicit exponent bounds for the record reduction. Here k is
the integer B₀ from the large orbit test. -/
set_option autoImplicit false
namespace QIso.Records
open Short Schreier Glue
universe u v w
variable {G : Type u} [Group G]

variable {a b k d z : ℕ}

theorem depth (hk : 0 < k) : (2:ℕ)^(a*d*d) < (2^(k*d)+1)^(a*d/k+1) := by
  have h := (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self (a*d/k))
  have u : a*d*d ≤ k*d*(a*d/k+1) := calc
    _ ≤ (a*d/k+1)*k*d := Nat.mul_le_mul_right d h.le
    _ = _ := by ring
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) u).trans_lt
    (by rw [pow_mul]; exact Nat.pow_lt_pow_left (Nat.lt_succ_self _) (Nat.succ_ne_zero _))

theorem prefix_charge (n : ℕ) (hn : n*k ≤ a*d)
    (bound : 100*(a+1)*(b+1)*z ≤ k) :
    (b+1)*d*n*(100*z) ≤ d*d := by
  have h := (Nat.mul_le_mul_left n bound).trans hn
  apply Nat.le_of_mul_le_mul_left _ (show 0 < a+1 from Nat.succ_pos a)
  calc
    _ = n*(100*(a+1)*(b+1)*z)*d := by ring
    _ ≤ a*d*d := Nat.mul_le_mul_right d h
    _ ≤ _ := by rw [Nat.add_mul,one_mul,mul_assoc]; exact Nat.le_add_right _ _

theorem combined_charge (n : ℕ) (hn : n*k ≤ a*d) (hz : 0 < z)
    (bound : 100*(a+1)*(b+1)*z ≤ k) (large : 2*(b+1)*z ≤ d) :
    (b*d+1)*(n+1) ≤ d*d/z := by
  have hd : 0 < d := lt_of_lt_of_le (by positivity) large
  have p := prefix_charge n hn bound
  have q := Nat.mul_le_mul_right d large
  have m : b*d+1 ≤ (b+1)*d := by rw [Nat.succ_mul]; omega
  apply (Nat.le_div_iff_mul_le hz).mpr
  refine (Nat.mul_le_mul_right z (Nat.mul_le_mul_right (n+1) m)).trans ?_
  linarith [Nat.zero_le ((b+1)*d*n*z)]

theorem leaf_charge (n : ℕ) (hn : n*k ≤ a*d) (hz : 0 < z)
    (bound : 100*(a+1)*(b+1)*z ≤ k) :
    b*d*n ≤ d*d/(100*z) := by
  apply (Nat.le_div_iff_mul_le (by positivity)).mpr
  refine le_trans ?_ (prefix_charge n hn bound)
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ b)))

omit [Group G] in
theorem calls {m n : ℕ} {R : Run G} (cost : Within m n R) (size : m ≤ 2^(b*d))
    (hn : n*k ≤ a*d) (hz : 0 < z)
    (bound : 100*(a+1)*(b+1)*z ≤ k) (large : 2*(b+1)*z ≤ d) :
    R.nodes + R.comparisons ≤ 2^(d*d/z) ∧ R.leaves ≤ 2^(d*d/(100*z)) := by
  have h : m+1 ≤ 2^(b*d+1) := by
    rw [pow_succ]
    have : (0:ℕ) < 2^(b*d) := by positivity
    omega
  have v : max m 1 ≤ 2^(b*d) := max_le size (by exact pow_pos (by decide : (0 : ℕ) < 2) _)
  constructor
  · refine cost.1.trans ((Nat.pow_le_pow_left h _).trans ?_)
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (combined_charge n hn hz bound large)
  refine cost.2.trans ((Nat.pow_le_pow_left v _).trans ?_)
  rw [←pow_mul]
  exact Nat.pow_le_pow_right (by decide) (leaf_charge n hn hz bound)

end QIso.Records
