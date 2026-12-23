import Quasigroup.WindowParameters

/-! Use integer comparisons even at exact powers of two. The shift by n − 1 belongs inside the division. -/
set_option autoImplicit false
namespace QIso.WindowRun
open Finset
universe u v
variable {Ω : Type v} {G : Type u} {p r : ℕ}
set_option maxHeartbeats 1550000
set_option synthInstance.maxSize 17200
set_option synthInstance.maxHeartbeats 295000

open Entropy Entropy.Window

def scale (m n : ℕ) := 1 + Nat.clog 2 ((m + n - 1) / n)

def radius (p m n : ℕ) :=
  let a := scale m n
  2^34 * (a * (Nat.clog 2 p + Nat.clog 2 (2*a)))

theorem clog {m : ℕ} (hm : 0 < m) : Nat.clog 2 m = lg m := by
  suffices ∀ k : ℕ, Nat.clog 2 m ≤ k ↔ lg m ≤ k from
    le_antisymm ((this _).mpr le_rfl) ((this _).mp le_rfl)
  intro k
  rw [Nat.clog_le_iff_le_pow (by decide), lg, Nat.ceil_le,
    Real.logb_le_iff_le_rpow (by norm_num) (by positivity), Real.rpow_natCast]
  norm_cast

theorem scale_eq {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    scale m n = countScale (Real.logb 2 m - Real.logb 2 n) := by
  unfold scale countScale
  rw [← Real.logb_div (by positivity) (by positivity)]
  congr 1
  suffices ∀ k : ℕ, Nat.clog 2 ((m+n-1)/n) ≤ k ↔
      ⌈Real.logb 2 ((m:ℝ)/n)⌉₊ ≤ k from
    le_antisymm ((this _).mpr le_rfl) ((this _).mp le_rfl)
  intro k
  rw [Nat.clog_le_iff_le_pow (by decide), Nat.div_le_iff_le_mul hn, Nat.ceil_le,
    Real.logb_le_iff_le_rpow (by norm_num) (by positivity), Real.rpow_natCast,
    div_le_iff₀ (by positivity)]
  norm_cast
  omega

theorem radius_eq {p m n : ℕ} (hp : 0 < p) (hm : 0 < m) (hn : 0 < n) :
    radius p m n = limit p (Real.logb 2 m - Real.logb 2 n) := by
  have h : 0 < 2 * scale m n := by unfold scale; omega
  simp only [radius, limit, budget, complexity]
  rw [clog hp, clog h, scale_eq hm hn]

end QIso.WindowRun

