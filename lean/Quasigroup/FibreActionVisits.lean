import Quasigroup.FibreActionLocate

/-! One orbit query counts generator tests in the tour and an upper bound for the final scan. The previous level supplies its own point comparison. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreAction
open Glue Active Equiv
universe u
variable {G H Z : Type u} [Group G] [Group H] [Group Z]
set_option maxHeartbeats 3400000
set_option synthInstance.maxSize 19000
variable (B : Board H) (N : Subgroup H)
open Short
variable (L : List H) (p : groupOf L = N)
open Schreier

def tests (x : B.X) :=
  letI := B.labels.present
  letI := B.labels.dec
  letI := B.action
  trialCost (Position.fixes x) L (Fintype.card B.X) + (Position.reps L x).length

def tourFee (b q : ℕ) := (b+1)*(2*q*b*b)+b

theorem visits (x : B.X) : tests B L x ≤ tourFee B.degree L.length := by
  letI := B.labels.present
  letI := B.labels.dec
  letI := B.action
  have h := Position.tour_bound L x
  rw [tourFee,Board.degree,Nat.card_eq_fintype_card]
  exact Nat.add_le_add (actual_queries h) h

theorem tourFee_mono {b d q r : ℕ} (e : b ≤ d) (f : q ≤ r) : tourFee b q ≤ tourFee d r :=
  Nat.add_le_add (Nat.mul_le_mul (Nat.succ_le_succ e) (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ f) e) e)) e
end QIso.FibreAction

