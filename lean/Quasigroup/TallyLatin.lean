import Quasigroup.TallyBound
import Quasigroup.LatinBound

/-! Include all choices of origins and roles in the sum of the recorded charges, followed by a final aggregation on the three tagged copies. -/
noncomputable section
set_option autoImplicit false
namespace QIso.Follow.Tally
open Stack Geometry.ZScale Agenda Equiv
variable {n : ℕ} {ε : ℝ} (h : Ready n (exponent n ε)) (P Q : Table (Fin n))
variable (hp : 0 < ε) (he : ε ≤ 1/15)

open Latin
variable (a : Fin n × Fin n) (m : Mode)

def aggregate :=
  m.total P Q a (work h) + m.sifts P Q a (Mode.reference hp he h)

theorem sum_pad {I : Type} (f : I → ℕ) (u : ℕ) (L : List I) :
    (L.map fun i => f i + u).sum = (L.map f).sum + L.length*u := by
  induction L with
  | nil => simp
  | cons i L ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,List.length_cons,
      ih,Nat.succ_mul]
    omega

theorem pad_total :
    m.total P Q a (padded h) = m.total P Q a (work h) + m.calls n*overhead n := by
  rw [← Mode.size]
  exact sum_pad (Mode.ask P Q a (work h)) (overhead n) (m.menu (Miller.standard n))

theorem aggregate_bound :
    (aggregate h P Q hp he a m : ℝ) ≤ limit n ε := by
  have pn : 0 < n := Nat.lt_of_lt_of_le (by decide) h.lowerN
  have count : 0 < m.calls n := Nat.mul_pos (by cases m <;> decide) (pow_pos pn _)
  have i : aggregate h P Q hp he a m ≤ m.total P Q a (padded h) := by
    rw [pad_total]
    apply Nat.add_le_add_left
    exact (m.compression P Q a _ (Mode.reference_short hp he h)).trans
      ((post m).trans (Nat.le_mul_of_pos_left _ count))
  apply (Nat.cast_le.mpr i).trans
  exact m.total_real P Q a pn (by unfold limit; positivity)
    (fun R S => weighted_bound h R S hp he (factor m))

def LatinStatement :=
  m.Statement P Q a hp he h ∧ (aggregate h P Q hp he a m : ℝ) ≤ limit n ε

theorem latin : LatinStatement h P Q hp he a m :=
  ⟨m.checked P Q a hp he h,aggregate_bound h P Q hp he a m⟩

include hp he in
theorem combined :
    ∀ᶠ n : ℕ in Filter.atTop, ∃ h : Ready n (exponent n ε), ∀ P Q : Table (Fin n),
      Specification h P Q ∧ ∀ (a : Fin n × Fin n) (m : Mode),
        LatinStatement h P Q hp he a m := by
  filter_upwards [eventually_ready hp he] with n j
  exact ⟨j,fun R S => ⟨checked j R S hp he,fun e k => latin j R S hp he e k⟩⟩

end QIso.Follow.Tally

