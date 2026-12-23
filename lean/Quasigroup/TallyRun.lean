import Quasigroup.TallySpread

/-! A receipt list for arbitrary input tables and the canonical source schedule. Count its entries, its charges and both kinds of point comparison. -/
noncomputable section
set_option autoImplicit false
namespace QIso.Follow.Tally
open Stack Geometry.ZScale Agenda Equiv
variable {n : ℕ} {ε : ℝ} (h : Ready n (exponent n ε)) (P Q : Table (Fin n))

def standard := setup h (Fintype.card_fin n).le (le_refl coeff)
def ledger := receipts (standard h) (reference P Q) (root h) coeff
def tests := calls (standard h) (reference P Q) (root h) coeff
def units := cost (standard h) (reference P Q) (root h) coeff
def work := units h P Q + sifts h P Q
def padded := work h P Q + overhead n

theorem entries : (ledger h P Q).length = (referenceTree h P Q).nodes := by
  unfold ledger referenceTree search
  exact (traverses (standard h) (reference P Q) (root h) coeff (le_refl (coeff:ℝ))).1

theorem uniform : ∀ r ∈ ledger h P Q, Valid (parameters h coeff) n (exponent n ε) r :=
  all_valid (standard h) _ _ _

theorem length : (tests h P Q).length ≤ units h P Q :=
  calls_length (standard h) _ _ _

theorem test_bound : ∀ c ∈ tests h P Q, ∃ l : List Carry.Axis,
    Registers (parameters h coeff) n l ∧ priced (parameters h coeff) l n (exponent n ε) c :=
  calls_valid (standard h) _ _ _

theorem unit_bound :
    units h P Q ≤ (referenceTree h P Q).nodes * allowance n (exponent n ε) := by
  unfold referenceTree search
  exact upper (standard h) (reference P Q) (root h) coeff (le_refl (coeff:ℝ))

theorem padded_bound (hp : 0 < ε) (he : ε ≤ 1/15) :
    padded h P Q ≤ (referenceTree h P Q).nodes * rate n (exponent n ε) := by
  have u : 1 ≤ n := (show 1 ≤ 2 by decide).trans h.lowerN
  rw [rate,mul_add,mul_add]
  exact Nat.add_le_add (Nat.add_le_add (unit_bound h P Q)
    ((sifts_bound h P Q hp he).trans (Nat.mul_le_mul_left _ (pre u))))
      (Nat.le_mul_of_pos_left _ (positive _))

end QIso.Follow.Tally

