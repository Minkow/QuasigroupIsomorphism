import Quasigroup.MiddleRestart
import Quasigroup.EnergyAffineGrid

/-! Fold both energy scans into one bounded list. Index zero checks the original set, all other indices check the rare sums at the smaller energy threshold. -/
set_option autoImplicit false
namespace QIso.Middle
open Finset
universe u v w i t
variable {W g a b j k s d l m p r : ℕ}
open Forecast Energy
variable {η ζ : ℝ} {X : Type u} [AddCommGroup X] [DecidableEq X] [Fintype X]
  {Y : Type v} [AddCommGroup Y] [DecidableEq Y] [Fintype Y]
  (A : Finset X) {B : Finset X} (h : Conditions W g d η)
open Returns

def atLength (g : ℕ) (j : ℕ) := if j = 0 then A else sumsAt A (2^g) j
def loss (W g j : ℕ) := if j = 0 then level W g 11 else level W g 4

def excess (k : ℕ) := decide (A.card^3 ≤ 2^k * addEnergy A A)

def query (W g j : ℕ) :=
  let S := atLength A g j
  decide (A.card ≤ S.card) && excess S (loss W g j)

def detect (W g s : ℕ) := (List.range (s+1)).find? (query A W g)

omit [Fintype X] in
theorem positive : excess A k = true ↔ dyadic k*num A^3 ≤ Energy.power A := by
  rw [excess,decide_eq_true_eq,power_irrel,dyadic,inv_mul_eq_div,
    div_le_iff₀ (by positivity),mul_comm ((addEnergy A A:ℕ):ℝ),num]
  norm_cast

theorem detect_some (q : detect A W g s = some j) :
    j < s+1 ∧ A.card ≤ (atLength A g j).card ∧
      dyadic (loss W g j)*num (atLength A g j)^3 ≤ Energy.power (atLength A g j) := by
  have u := List.find?_some q
  simp only [query,Bool.and_eq_true,decide_eq_true_eq,positive] at u
  exact ⟨List.mem_range.mp (List.mem_of_find?_eq_some q),u⟩

theorem detect_none (q : detect A W g s = none) :
    Energy.power A ≤ dyadic (level W g 11)*num A^3 ∧
      Low A (2^g) (s+1) (dyadic (level W g 4)) := by
  have v (i : ℕ) (u : i < s+1) (e : A.card ≤ (atLength A g i).card) :
      Energy.power (atLength A g i) ≤ dyadic (loss W g i)*num (atLength A g i)^3 := by
    have f := List.find?_eq_none.mp q i (List.mem_range.mpr u)
    simp only [query,Bool.and_eq_true,decide_eq_true_eq,e,true_and,positive] at f
    exact le_of_not_ge f
  refine ⟨v 0 (by omega) le_rfl,?_⟩
  intro i a b t
  have y := v i b
  rw [loss,atLength,if_neg (by omega : i ≠ 0),if_neg (by omega : i ≠ 0)] at y
  exact y (Nat.cast_le (α := ℝ) |>.mp t)

theorem length_change (e : X ≃+ Y) {C : Finset Y} (c : carries e.toEquiv A C)
    (g j : ℕ) : carries e.toEquiv (atLength A g j) (atLength C g j) := by
  unfold atLength
  split
  · exact c
  exact sums_move _ c _

end QIso.Middle

