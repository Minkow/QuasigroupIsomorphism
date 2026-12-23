import Quasigroup.SourcePlanScale
import Quasigroup.TallySpread

/-! Allow for the full source computation on every target vertex. This overcharge also pays for target branches that are never visited. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.SourcePlan
open Finset Geometry
universe u v
set_option maxHeartbeats 1450000
set_option synthInstance.maxSize 14200
set_option synthInstance.maxHeartbeats 260000
open Agenda Geometry.Stage Geometry.ZScale
variable {α : Type u} [Fintype α] {P : Table α}
  {H : Stage P} {s : Stack.Scale} {n z : ℕ} {p : Page H}
  {C D : Config P} {k : ℕ}
variable {K : Stage P} {L : List (Page H)}

open Follow
def rate (n z : ℕ) := n^(10*z^12) + Tally.rate n z
def spread (n z : ℕ) := rate n z*(6*n^2)

variable (j : Ready n z)
include j

theorem spread_le : spread n z ≤ n^(16*z^12) := by
  have a := j.lowerN
  have p : 0 < n := by omega
  have z1 : 1 ≤ z^12 := one_le_pow₀ j.largeZ.pos
  have h : 6 ≤ n^3 := (by decide : 6 ≤ 2^3).trans (Nat.pow_le_pow_left a _)
  have u : Tally.spread n z ≤ n^(10*z^12+5) :=
    (Tally.spread_le j).trans (Nat.pow_le_pow_right p (by omega))
  have t : n^(10*z^12)*(6*n^2) ≤ n^(10*z^12+5) := by
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h)).trans_eq (by rw [← pow_add,← pow_add])
  rw [spread,rate,add_mul]
  change _ + Tally.spread n z ≤ _
  calc
    _ ≤ 2*n^(10*z^12+5) := by omega
    _ ≤ n*n^(10*z^12+5) := Nat.mul_le_mul_right _ a
    _ ≤ _ := by rw [← pow_succ']; exact Nat.pow_le_pow_right p (by omega)

end QIso.SourcePlan

