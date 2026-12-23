import Quasigroup.SourcePlanThreshold

/-! The marker lengths, characteristic cutoff and outer search fuel all fit at the original order. No estimate here uses the cardinality of the current mark as an upper bound on the characteristic. -/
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

variable (j : Ready n z)
include j

theorem power : 2^(z^15) ≤ n := by
  rw [integer (lt_of_lt_of_le (by decide) j.lowerN),logCount_two,Nat.cast_pow]
  exact j.fit

theorem sizes : z^12 ≤ n ∧ bound z ≤ n := by
  have large : 8 ≤ z := (by decide : 8 ≤ 10^36).trans j.largeZ
  have p := j.largeZ.pos
  have a := Nat.pow_le_pow_right p (by decide : 12 ≤ 15)
  have c : 8*z ≤ z^15 := (Nat.mul_le_mul_right _ large).trans
    ((pow_two z).symm.trans_le (Nat.pow_le_pow_right p (by decide)))
  exact ⟨a.trans (Nat.lt_two_pow_self.le.trans (power j)),
    (Nat.pow_le_pow_right (by decide : 0 < 2) c).trans (power j)⟩

theorem constant : 2*coeff+9 ≤ n :=
  ((by decide : 2*coeff+9 ≤ 10^36).trans j.largeZ).trans
    ((Nat.le_self_pow (by decide) _).trans (sizes j).1)

theorem fuel_le : Stack.fuel coeff n ≤ n^4 := by
  have p : 0 < n := lt_of_lt_of_le (by decide) j.lowerN
  have h : n.log2+1 ≤ n := Nat.lt_two_pow_self.trans_le (Nat.log2_self_le (by positivity))
  have e : (2*coeff+9)*(n.log2+1)^2 ≤ n^3 :=
    (Nat.mul_le_mul (constant j) (Nat.pow_le_pow_left h _)).trans_eq (pow_succ' n 2).symm
  rw [Stack.fuel,pow_succ' n 3]
  have t := Nat.mul_le_mul_right (n^3) j.lowerN
  have q := pow_pos p 3
  omega

end QIso.SourcePlan

