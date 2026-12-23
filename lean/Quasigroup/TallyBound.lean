import Quasigroup.TallyRun

/-! Compute the common bound for every input. It concerns events and sifts. A bit complexity statement would additionally require implementations of the operations that generated the events. -/
noncomputable section
set_option autoImplicit false
namespace QIso.Follow.Tally
open Stack Geometry.ZScale Agenda Equiv
variable {n : ℕ} {ε : ℝ} (h : Ready n (exponent n ε)) (P Q : Table (Fin n))
variable (hp : 0 < ε) (he : ε ≤ 1/15)

def limit (n : ℕ) (ε : ℝ) : ℝ :=
  2^((6*(coeff:ℝ)+18)*(Real.logb 2 n)^((2:ℝ)-ε))

include hp he in
theorem weighted_bound {r : ℕ} (p : r ≤ 6*n^2) :
    (padded h P Q:ℝ)*r ≤ limit n ε := by
  have a : padded h P Q*r ≤ (referenceTree h P Q).nodes * spread n (exponent n ε) := by
    rw [spread,← mul_assoc]
    exact Nat.mul_le_mul (padded_bound h P Q hp he) p
  have b : ((referenceTree h P Q).nodes : ℝ)*spread n (exponent n ε) ≤ limit n ε :=
    (Follow.priced h (Fintype.card_fin n).le (le_refl coeff)
      (reference P Q) (root h) hp he (by positivity) (reserve h)).2.2
  exact le_trans (by exact_mod_cast a) b

def Specification :=
  Follow.Specification h P Q ∧
  compressed h P Q = answer h P Q ∧
  (ledger h P Q).length = (referenceTree h P Q).nodes ∧
  (∀ r ∈ ledger h P Q, Valid (parameters h coeff) n (exponent n ε) r) ∧
  (tests h P Q).length ≤ units h P Q ∧
  (work h P Q:ℝ) ≤ limit n ε

include hp he in
theorem checked : Specification h P Q := by
  have p : 1 ≤ n := (show 1 ≤ 2 by decide).trans h.lowerN
  have v := weighted_bound h P Q hp he (r := 1) (Nat.mul_pos (by decide) (pow_pos p _))
  rw [Nat.cast_one,mul_one] at v
  exact ⟨Follow.checked hp he h P Q,compressed_eq h P Q,entries h P Q,uniform h P Q,
    length h P Q,le_trans (Nat.cast_le.mpr (Nat.le_add_right _ _)) v⟩

include hp he in
theorem eventually_checked :
    ∀ᶠ n : ℕ in Filter.atTop, ∃ h : Ready n (exponent n ε),
      ∀ P Q : Table (Fin n), Specification h P Q := by
  filter_upwards [eventually_ready hp he] with n j
  exact ⟨j,fun R S => checked j R S hp he⟩

end QIso.Follow.Tally

