import Quasigroup.RebuiltPrice
import Quasigroup.TallyLatin

/-! A single solver supplies all origin and role trials. Each child is charged on its actual input, with the final compression on the three tagged copies charged once. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Rebuilt
open Stack Geometry Agenda Equiv Follow KnownBoard PrimeCuts
variable {n c : ℕ} {ε : ℝ} (law : Laws.{0} c) (w : FibreScale.Ready n c ε)
    (P Q : Table (Fin n))
set_option maxHeartbeats 3700000
set_option synthInstance.maxSize 21000
set_option synthInstance.maxHeartbeats 360000
open Latin
variable (a : Fin n × Fin n) (m : Mode)

def provider : Provider (Fin n) where
  run := answer law w
  correct R S := (Records.matches_iff _ _).mp (answer_exact law w R S)

theorem provider_short : Mode.ShortOutput (provider law w) :=
  fun R S _ _ h => (short_output law w R S h).2.2

def aggregate :=
  m.total P Q a (total law w) + m.sifts P Q a (provider law w)

theorem pad_total :
    m.total P Q a (padded law w) = m.total P Q a (total law w) + m.calls n*Tally.overhead n := by
  rw [← Mode.size]
  exact Tally.sum_pad (Mode.ask P Q a (total law w)) (Tally.overhead n)
    (m.menu (Miller.standard n))

theorem aggregate_bound : (aggregate law w P Q a m : ℝ) ≤ limit n c ε := by
  have pn : 0 < n := Nat.lt_of_lt_of_le (by decide) w.core.big
  have count : 0 < m.calls n := Nat.mul_pos (by cases m <;> decide) (pow_pos pn _)
  have i : aggregate law w P Q a m ≤ m.total P Q a (padded law w) := by
    rw [pad_total]
    apply Nat.add_le_add_left
    exact (m.compression P Q a _ (provider_short law w)).trans
      ((Tally.post m).trans (Nat.le_mul_of_pos_left _ count))
  apply (Nat.cast_le.mpr i).trans
  exact m.total_real P Q a pn (by unfold limit; positivity)
    (fun R S => weighted_bound law w R S (Tally.factor m))

theorem latin :
    m.Specification P Q (m.solve P Q a (provider law w)) ∧
    (aggregate law w P Q a m : ℝ) ≤ limit n c ε :=
  ⟨m.correct _ _ _ _, aggregate_bound law w P Q a m⟩

end QIso.Rebuilt

