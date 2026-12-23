import Quasigroup.FlagRunRules

/-! Explicit common numerical hypotheses for every possible state, including states outside the reference search. The bit size of the terminal action is controlled by the current number of flag intervals. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FlagRun
open Carry Wiring Shifts FlagFrame FlagShear Short Schreier Glue
universe u v w z
variable {I : Type v} {A : I → Axis.{u}} {X : Type (max u v)} {Z : Type z}
    [MulAction (Changes A) X] [Fintype X] {d n m T a : ℕ} {η τ : ℝ}
variable [Fintype I]

structure Limits where
  d : ℕ
  n : ℕ
  D : ℕ
  W : ℕ
  T : ℕ
  a : ℕ
  h : ℕ
  η : ℝ
  ξ : ℝ

namespace Limits
variable (p : Limits)
def budget := p.η * p.d
def cap := p.D * (2*(p.h+1))^3

structure Ready (A : I → Axis.{u}) (m : ℕ) : Prop where
  square : Squarefree p.n
  base : p.n ≤ 2^p.T
  multiple : ∀ i, (A i).p ∣ p.n
  primes : ∀ i, (A i).p ≤ 2^p.W
  mass : Nat.card (Tuple A) ≤ 2^p.d
  input : (p.n+1)*(m+1) ≤ 2^p.D
  floor : 4 ≤ p.budget
  small : (p.W:ℝ) ≤ p.budget
  height : p.d+Fintype.card I*p.budget ≤ p.h*p.budget
  width : p.h * 2 * (p.a+1) ≤ p.T
  nonneg : 0 ≤ p.ξ
  copies : ⌊168*p.ξ⌋₊ ≤ p.a+1
  large : 200*(1+p.ξ)*p.W ≤ 20*p.budget
  support : p.cap ≤ p.ξ*(20*p.budget)
  enough : Restriction.Enough p.d
  range : Panel.Range p.W p.T p.d p.η (p.η^2)

open Geometry
namespace Ready
variable {p : Limits} (r : p.Ready A m)
include r

theorem positive : 0 < p.budget := by linarith [r.floor]

theorem field (i : I) : Real.logb 2 (A i).p ≤ p.W :=
  (logCount_mono (r.primes i)).trans_eq (logCount_two _)

theorem bits : Entropy.Window.logOrder (Tuple A) ≤ p.d :=
  (logCount_mono r.mass).trans_eq (logCount_two _)

theorem short {F : Atlas A} (h : FlagBudget.Normal p.budget F.record) :
    FlagBudget.height F.record ≤ p.h := by
  have a := FlagBudget.short r.floor h
  rw [F.total,F.length] at a
  exact Nat.cast_le.mp (le_of_mul_le_mul_right (a.trans
    ((add_le_add r.bits le_rfl).trans r.height)) r.positive)

theorem span {F : Atlas A} (h : FlagBudget.Normal p.budget F.record) :
    p.D*(2*(FlagBudget.height F.record+1))^3 ≤ p.cap :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.mul_le_mul_left _ (Nat.succ_le_succ (r.short h))) _)

end Ready
end Limits

end QIso.FlagRun

