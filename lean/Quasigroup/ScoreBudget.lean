import Quasigroup.ScoreScale

/-! Count all survivors, including ties, over the whole affine space of shifts. The sharp factor is the number of units. -/
noncomputable section
set_option autoImplicit false
namespace QIso.Fourier.Score
open Finset
universe u v w t
variable {n : ℕ} [NeZero n]
open Shifts
open scoped ComplexConjugate
open scoped Classical
open Predictor
variable {G : Type u} [AddCommGroup G] [Fintype G] [Module (ZMod n) G]
  (g : G → ℤ) (q : G → ZMod n)

def table (q : G → ZMod n) (χ : Dual G) (x : G) := q x + row n χ x

theorem total :
    ∑ χ : Dual G, score g (table q χ) = (units n).card * energy (complex g) := by
  unfold score table
  rw [sum_comm]
  exact (sum_congr rfl (fun u h => all_shifts g q ((unit_mem u).mp h))).trans
    (by simp)

def hits (a b : ℕ) :=
  univ.filter fun χ : Dual G => passes g (table q χ) a b

variable {a b : ℕ}

theorem budget (p : 0 < b) :
    (hits g q a b).card*((a:ℝ)/b)^2 ≤ (units n).card*energy (complex g) := by
  rw [← total g q]
  calc
    _ = ∑ _ ∈ hits g q a b, ((a:ℝ)/b)^2 := by simp
    _ ≤ ∑ χ ∈ hits g q a b, score g (table q χ) :=
      sum_le_sum (fun χ h => (passes_iff g _ p).mp (mem_filter.mp h).2)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun χ _ _ => sum_nonneg (fun _ _ => sq_nonneg _))

theorem limit (p : 0 < b) (s : Small (complex g)) :
    (hits g q a b).card*((a:ℝ)/b)^2 ≤ (n:ℝ) := by
  apply (budget g q p).trans
  exact (mul_le_of_le_one_right (Nat.cast_nonneg _) s.energy_bound).trans
    (Nat.cast_le.mpr (units_le _))

theorem retained (p : 0 < b) (χ : Dual G)
    (h : (a:ℝ)/b ≤ ‖correlation (complex g) (table q χ)‖) :
    χ ∈ hits g q a b :=
  mem_filter.mpr ⟨mem_univ _,passes_of g _ p h⟩

end QIso.Fourier.Score

