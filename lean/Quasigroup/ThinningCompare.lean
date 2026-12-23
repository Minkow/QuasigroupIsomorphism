import Quasigroup.ThinningCut

/-! Clear the denominator of the rational exponent once. Both decisions use natural numbers and include the equality case. -/
set_option autoImplicit false
namespace QIso.Thinning
open Finset Energy
universe u v w t
variable {X : Type u} [AddCommGroup X] [DecidableEq X] [Fintype X]
  {Y : Type v} [AddCommGroup Y] [DecidableEq Y] [Fintype Y]
  (A : Finset X) {B : Finset Y} {p W l d a b : ℕ} {η : ℝ}

def tiny (a b : ℕ) := decide (A.card^b ≤ 2^a)

def cross (a b : ℕ) :=
  decide (A.card^(10*b)*2^a ≤ (Fintype.card X)^(10*b))

structure Ratio (η : ℝ) (d a b : ℕ) : Prop where
  pos : 0 < b
  eq : η*d*b = a

theorem ratio {i j : ℕ} (v : 0 < j) : Ratio ((i:ℝ)/j) d (i*d) j := by
  refine ⟨v,?_⟩
  push_cast
  field_simp

variable (h : Ratio η d a b)
include h

omit [AddCommGroup X] [DecidableEq X] [Fintype X] in
theorem tiny_iff : tiny A a b = true ↔ num A ≤ 2^(η*d) := by
  have y : ((2:ℝ)^(η*d))^b = (2:ℝ)^a := by
    rw [← Real.rpow_mul_natCast (by norm_num),h.eq,Real.rpow_natCast]
  rw [tiny,decide_eq_true_eq,← pow_le_pow_iff_left₀ (num_zero A)
    (by positivity : 0 ≤ (2:ℝ)^(η*d)) h.pos.ne',y,num]
  norm_cast

omit [DecidableEq X] in
theorem cross_iff (u : A.Nonempty) : cross A a b = true ↔ η*d/10 ≤ loss A := by
  have e : ((2:ℝ)^(η*d/10))^(10*b) = (2:ℝ)^a := by
    rw [← Real.rpow_mul_natCast (by norm_num),← Real.rpow_natCast _ a,← h.eq]
    push_cast
    congr 1
    ring
  have j : ((2:ℝ)^loss A) = Fintype.card X/num A := by
    have v := deficit A u
    rw [mass,div_mul_eq_mul_div,div_eq_iff (by positivity : (Fintype.card X:ℝ) ≠ 0),one_mul] at v
    exact (eq_div_iff (num_pos.mpr u).ne').mpr ((mul_comm _ _).trans v)
  have b' := Nat.mul_pos (by decide : 0 < 10) h.pos
  rw [cross,decide_eq_true_eq,← Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ)<2),
    ← pow_le_pow_iff_left₀ (by positivity : 0 ≤ (2:ℝ)^(η*d/10)) (by positivity) b'.ne',e,j,div_pow,
    le_div_iff₀ (pow_pos (num_pos.mpr u) _),mul_comm,num]
  norm_cast

omit [DecidableEq X] in
theorem early (u : A.Nonempty) (k : (Fintype.card X:ℝ) ≥ 2^(20*η*d))
    (z : loss A ≤ η*d) (pos : 0 < η*d) :
    tiny A a b ≠ true := by
  rw [ne_eq,tiny_iff A h]
  intro v
  have t := cost A u z
  have d' := k.trans (t.trans (mul_le_mul_of_nonneg_right v (by positivity)))
  rw [← Real.rpow_add (by norm_num),Real.rpow_le_rpow_left_iff (by norm_num)] at d'
  linarith

end QIso.Thinning

