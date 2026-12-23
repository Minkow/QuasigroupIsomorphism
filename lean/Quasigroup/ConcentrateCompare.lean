import Quasigroup.ConcentrateLoss

/-! Keep order and index comparisons as inequalities on integers. The forward and reverse errors share a single allowance. -/
noncomputable section
set_option autoImplicit false
open scoped Pointwise
namespace QIso.Concentration
open Finset Entropy
universe u v w i j t
variable {X : Type u} [AddCommGroup X] {Y : Type v} [AddCommGroup Y]
  {S : Finset X} {T : Finset Y} {e : X ≃+ Y}
  (c : Energy.carries e.toEquiv S T) (U : AddSubgroup X)
variable [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
variable {p W g d k a : ℕ} {η ζ : ℝ}
open Forecast
variable (A : Finset X)
variable {x : X}
open Middle
variable (u : accept A k x = true)
variable [Fact p.Prime] [Module (ZMod p) X] (h : Extent X p W d)

theorem errors {a b c m n : ℕ} {t : ℝ} (v : 0 < a) (w : 0 < b)
    (e : |Real.logb 2 (a:ℝ) - Real.logb 2 (b:ℝ)| ≤ t)
    (q : t+m ≤ n) (s : b ≤ c) (l : c ≤ 2^m*b) :
    a ≤ 2^n*c ∧ c ≤ 2^n*a := by
  have j : 0 < (a:ℝ) := Nat.cast_pos.mpr v
  have k : 0 < (b:ℝ) := Nat.cast_pos.mpr w
  have f : 0 < (c:ℝ) := Nat.cast_pos.mpr (w.trans_le s)
  have r : Real.logb 2 (b:ℝ) ≤ Real.logb 2 (c:ℝ) :=
    (Real.logb_le_logb (by norm_num) k f).mpr (Nat.cast_le.mpr s)
  have y : Real.logb 2 (c:ℝ) ≤ Real.logb 2 (2^m*(b:ℝ)) :=
    (Real.logb_le_logb (by norm_num) f (by positivity)).mpr (by exact_mod_cast l)
  rw [Real.logb_mul (by positivity) k.ne',Real.logb_pow,Real.logb_self_eq_one (by norm_num)] at y
  obtain ⟨e₁,e₂⟩ := abs_le.mp e
  have u : (a:ℝ) ≤ 2^n*c := by
    rw [← Real.logb_le_logb (by norm_num : (1:ℝ) < 2) j (by positivity),
      Real.logb_mul (by positivity) f.ne',Real.logb_pow,Real.logb_self_eq_one (by norm_num)]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have z : (c:ℝ) ≤ 2^n*a := by
    rw [← Real.logb_le_logb (by norm_num : (1:ℝ) < 2) f (by positivity),
      Real.logb_mul (by positivity) j.ne',Real.logb_pow,Real.logb_self_eq_one (by norm_num)]
    linarith
  exact_mod_cast And.intro u z

def pointed (k : ℕ) (x : X) :=
  if accept A k x then center (slice A k x) else ⊥

include h u in
theorem order (v : 1 ≤ k) :
    Nat.card (pointed A k x) ≤ 2^penalty W k*A.card ∧
    A.card ≤ 2^penalty W k*Nat.card (pointed A k x) := by
  rw [pointed,if_pos u]
  obtain ⟨a,b⟩ := distance A u h v
  obtain ⟨l,r⟩ := covers A u
  exact errors Nat.card_pos (card_pos.mpr (positive A u)) a b l r

include u in
omit [Fact p.Prime] [Module (ZMod p) X] in
theorem relabel (c : Energy.carries e.toEquiv A T) :
    Median.transport e (pointed A k x) = pointed T k (e x) := by
  rw [pointed,pointed,if_pos u,accept_move c,if_pos u]
  exact transport (slice_move c _) (positive A u)

end QIso.Concentration

