import Quasigroup.CarryAxes

/-! All auxiliary point domains together cost at most the product of the domain orders plus one position per retained factor. This bound includes trivial spaces. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Carry
open Finset Equiv Geometry Follow Factors
universe u v w t
variable {α G Γ Λ : Type u} [Group G] [Group Γ] [Group Λ]
  [Fintype α] {P Q : Table α} {H H' : Stage P} {K K' : Stage Q}
  {m n z k : ℕ} {b : ℝ} {A B : Subgroup (Perm α)}

open Entropy.Window

def orders (l : List Axis.{u}) := (l.map fun v => Nat.card v.V).prod

theorem orders_pos (l : List Axis.{u}) : 0 < orders l := by
  induction l with
  | nil => exact Nat.zero_lt_one
  | cons v l ih => exact Nat.mul_pos Nat.card_pos ih

theorem log_orders (l : List Axis.{u}) : Real.logb 2 (orders l) = volume l := by
  induction l with
  | nil => simp [orders,volume]
  | cons v l ih =>
    change Real.logb 2 (↑(Nat.card v.V*orders l) : ℝ) = logOrder v.V + volume l
    rw [Nat.cast_mul,Real.logb_mul (Nat.cast_pos.mpr Nat.card_pos).ne'
      (Nat.cast_pos.mpr (orders_pos l)).ne',ih]
    rfl

theorem count_cells (l : List Axis.{u}) : cells l + 1 ≤ orders l + l.length := by
  induction l with
  | nil => exact le_rfl
  | cons v l ih =>
    change Nat.card v.V + cells l + 1 ≤ Nat.card v.V * orders l + (l.length+1)
    nlinarith [orders_pos l,Nat.card_pos (α := v.V)]

theorem positions (l : List Axis.{u}) (n : ℕ) (pos : 0 < n)
    (budget : volume l ≤ 2 * Real.logb 2 n) : cells l + 1 ≤ n^2 + l.length := by
  have le : orders l ≤ n^2 := by
    apply Nat.cast_le (α := ℝ) |>.mp
    apply (Real.logb_le_logb (by norm_num : (1:ℝ)<2)
      (Nat.cast_pos.mpr (orders_pos l)) (by positivity)).mp
    rw [log_orders,Nat.cast_pow,Real.logb_pow]
    norm_num
    exact budget
  exact (count_cells l).trans (Nat.add_le_add_right le _)

end QIso.Carry

