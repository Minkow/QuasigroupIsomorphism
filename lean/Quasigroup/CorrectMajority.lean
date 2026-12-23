import Quasigroup.CorrectBallot
import Quasigroup.DistanceSeparate
import Quasigroup.EnergyEvent

/-! Strict majorities among finite rows. Ties do not produce a name, and spoiled rows are allowed to abstain. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Correct
open Finset Distance
universe u v w i j t
variable {m n r T d k : ℕ} [NeZero n]


open Fourier Energy
variable {A : Type u} [Fintype A] [Nonempty A] {p q : A → Prop}

def Most (p : A → Prop) := 1 < 2 * density p

theorem count [DecidablePred p] :
    Most p ↔ Fintype.card A < 2 * (univ.filter p).card := by
  rw [Most,Distance.fraction,← mul_div_assoc,
    lt_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos),one_mul]
  norm_cast

theorem clash (h : Most p) (b : Most q) : ∃ a, p a ∧ q a := by
  by_contra! e
  have v : density p + density q ≤ 1 := by
    unfold density
    rw [← mean_add]
    apply mean_bound
    intro a
    by_cases t : p a
    · simp [t,e a t]
    simp [t]
    split <;> norm_num
  unfold Most at h b
  linarith

theorem elect (h : 2 * density p < 1) (v : ∀ a, ¬p a → q a) : Most q := by
  have b : 1 ≤ density p + density q := by
    unfold density
    rw [← mean_add,← mean_const (A := A) (1:ℝ)]
    apply mean_le
    intro a
    by_cases t : p a
    · simp [t]
      split <;> norm_num
    simp [t,v a t]
  unfold Most
  linarith

end QIso.Correct

