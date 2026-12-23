import Quasigroup.LatinFactor

/-! Evaluate the total count of reference-tree nodes over all queries. The weighted one-tree bound avoids paying another constant in the exponent. -/
noncomputable section
set_option autoImplicit false
namespace QIso.Latin
open Equiv Finset Miller Schreier Short Glue Geometry.ZScale Agenda
variable {n z : ℕ} (P Q : Table (Fin n)) (a : Fin n × Fin n)
namespace Mode
variable (m : Mode) {ε : ℝ} (hp : 0 < ε) (he : ε ≤ 1/15)
  (h : Ready n (exponent n ε))

theorem total_real {f : Cost n} {t : ℝ} (hn : 0 < n) (pos : 0 ≤ t)
    (b : ∀ R S, (f R S:ℝ)*(m.calls n:ℝ) ≤ t) : (m.total P Q a f:ℝ) ≤ t := by
  have u : 0 < (m.calls n:ℝ) := by
    have v : 0 < m.options := by cases m <;> decide
    unfold calls
    positivity
  have r : (m.total P Q a f:ℝ) ≤ (m.calls n:ℝ)*(⌊t/(m.calls n:ℝ)⌋₊:ℝ) := by
    exact_mod_cast m.total_le P Q a (f := f) (fun R S => Nat.le_floor ((le_div_iff₀ u).mpr (b R S)))
  apply r.trans
  rw [mul_comm]
  exact (le_div_iff₀ u).mp (Nat.floor_le (div_nonneg pos u.le))

def referenceCost : Cost n := fun R S => (Follow.referenceTree h R S).nodes

include hp he in
theorem node_total : (m.total P Q a (referenceCost h) : ℝ) ≤
    2^((6*(coeff:ℝ)+18)*(Real.logb 2 n)^((2:ℝ)-ε)) := by
  refine m.total_real P Q a (lt_of_lt_of_le (by decide) h.lowerN) (by positivity) ?_
  intro R S
  exact (Follow.priced h (Fintype.card_fin n).le (le_refl coeff)
    (Follow.reference R S) (Follow.root h) hp he (by positivity) (m.poly h)).2.2

end Mode

end QIso.Latin

