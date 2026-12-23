import Quasigroup.LatinBudget

/-! Both equivalences on Latin squares. This statement bounds the sum of the outer node counts and, separately, the final subgroup sifts. It makes no time claim for the internal operations of the reference tree. -/
noncomputable section
set_option autoImplicit false
namespace QIso.Latin
open Equiv Finset Miller Schreier Short Glue Geometry.ZScale Agenda
variable {n z : ℕ} (P Q : Table (Fin n)) (a : Fin n × Fin n)
namespace Mode
variable (m : Mode) {ε : ℝ} (hp : 0 < ε) (he : ε ≤ 1/15)
  (h : Ready n (exponent n ε))

def reference (hp : 0 < ε) (he : ε ≤ 1/15) (h : Ready n (exponent n ε)) :
    Provider (Fin n) where
  run := Follow.answer h
  correct R S := (Records.matches_iff _ _).mp (Follow.checked hp he h R S).1

theorem reference_short : ShortOutput (reference hp he h) := by
  intro R S r L v
  exact ((Follow.checked hp he h R S).2.2.2.1 r L v).2.2

def Statement :=
  m.Specification P Q (m.solve P Q a (reference hp he h)) ∧
  m.sifts P Q a (reference hp he h) ≤ m.ceiling n ∧
  (m.total P Q a (referenceCost h) : ℝ) ≤
    2^((6*(coeff:ℝ)+18)*(Real.logb 2 n)^((2:ℝ)-ε))

theorem checked : m.Statement P Q a hp he h :=
  ⟨m.correct _ _ _ _,m.compression _ _ _ _ (reference_short hp he h),
   m.node_total P Q a hp he h⟩

theorem eventually_checked :
    ∀ᶠ n : ℕ in Filter.atTop, ∃ h : Ready n (exponent n ε),
      ∀ (P Q : Table (Fin n)) (a : Fin n × Fin n) (m : Mode), m.Statement P Q a hp he h := by
  filter_upwards [eventually_ready hp he] with n r
  exact ⟨r,fun R S x t => t.checked R S x hp he r⟩

end Mode

end QIso.Latin

