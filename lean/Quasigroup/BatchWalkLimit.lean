import Quasigroup.BatchWalkCutRead
import Quasigroup.NameRoundsBounds
import Quasigroup.ProductScan

/-! Bound the number of explicit positions in an equality comparison, independently of the order of the parameter group. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.BatchWalk
open Equiv Short Schreier Glue Carry KnownBoard Clifford PrimeCuts NameBoard NameLift Sweep
universe u v w t
variable {G : Type u} [Group G] {X Y Z D α β : Type u} {n c : ℕ} {ε : ℝ} {s : State G}
set_option maxHeartbeats 3700000
set_option synthInstance.maxSize 17600
set_option synthInstance.maxHeartbeats 360000

open Grow

structure Room (α : Type u) (n : ℕ) : Prop where
  big : 2 ≤ n
  size : Nat.card α ≤ n

namespace Room
variable [Finite α] (m : Room α n)
include m

theorem slice (A : Set α) : Nat.card ↥A ≤ n :=
  (Nat.card_le_card_of_injective _ Subtype.val_injective).trans m.size

omit [Finite α] in
theorem square (ε : ℝ) {X : Type u} [Finite X] (low : Nat.card X ≤ n+n^2) :
    Nat.card (X × X) ≤ limit n ε := by
  have p := m.big
  have l := binary p
  rw [Nat.card_prod]
  apply le_trans _ (NameRounds.Bounds.fits ε)
  have s := Nat.pow_le_pow_left l 4
  rw [←pow_mul,mul_comm (costLog n) 4] at s
  calc
    _ ≤ (n+n^2)*(n+n^2) := Nat.mul_le_mul low low
    _ ≤ (2*n^2)*(2*n^2) := Nat.mul_le_mul (by nlinarith) (by nlinarith)
    _ = 4*n^4 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ s

theorem letters (ε : ℝ) (A : Set α) :
    Nat.card (Letter A × Letter A) ≤ limit n ε := by
  apply m.square
  rw [Letter,Nat.card_sum,Nat.card_prod,pow_two]
  exact Nat.add_le_add (m.slice A) (Nat.mul_le_mul (m.slice A) (m.slice A))

theorem labels (ε : ℝ) (A : Set α) : Nat.card ↥A ≤ limit n ε := by
  have p := m.big
  exact (m.slice A).trans ((binary p).trans
    (Nat.pow_le_pow_right (by decide)
      (Nat.le_mul_of_pos_left _ (by unfold width; omega))))

end Room
end QIso.BatchWalk

