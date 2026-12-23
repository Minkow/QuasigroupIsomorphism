import Quasigroup.FlagRunLimits

/-! Convert a bound on terminal positions into the support inequalities for every active quotient. The base change in the logarithm cancels the same prime in its dimension. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FlagRun
open Carry Wiring Shifts FlagFrame FlagShear Short Schreier Glue
universe u v w z
variable {I : Type v} {A : I → Axis.{u}} {X : Type (max u v)} {Z : Type z}
    [MulAction (Changes A) X] [Fintype X] {d n m T a : ℕ} {η τ : ℝ}
variable [Fintype I]
open Geometry
namespace Limits.Ready
variable {p : Limits} (r : p.Ready A m) {F : Atlas A}
    (h : FlagBudget.Normal p.budget F.record)
include r h

theorem length : Fintype.card F.Key * 2 * (p.a+1) ≤ p.T :=
  (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (F.count.trans (r.short h)))).trans r.width

theorem enough_room {k : ℕ} (size : k + 1 ≤ 2^p.cap) :
    DiagonalAction.Space F.block k p.a p.ξ := by
  have a (j : F.Key) : 20*p.budget ≤ (F.block j).dim * Real.logb 2 (F.block j).p :=
    (F.big h j).trans_eq (F.block j).bits
  have positive (j : F.Key) : 0 < Real.logb 2 (F.block j).p :=
    lt_of_lt_of_le zero_lt_one (F.block j).log_prime
  refine ⟨r.nonneg,r.copies,?_,?_⟩
  · intro j
    apply le_of_mul_le_mul_right _ (positive j)
    have v : Real.logb 2 (F.block j).p ≤ p.W := r.field j.1
    exact (mul_le_mul_of_nonneg_left v (by linarith [r.nonneg] : 0 ≤ 200*(1+p.ξ))).trans
      (r.large.trans (a j))
  intro j
  apply le_of_mul_le_mul_left _ (positive j)
  have b : (1:ℝ) < (F.block j).p := by exact_mod_cast (F.block j).prime.one_lt
  rw [Real.mul_logb (by linarith) b.ne' (by linarith),mul_comm (Real.logb _ _),mul_assoc]
  have t := (logCount_mono ((Nat.le_succ k).trans size)).trans_eq (logCount_two _)
  exact t.trans (r.support.trans (mul_le_mul_of_nonneg_left (a j) r.nonneg))

theorem cases_of {b : Board F.stabilizer} {t : ℕ} (q : EndStage b F.diagonal p.n t)
    (size : q.route.last.degree+1 ≤ 2^p.cap) :
    F.Divide p.budget b.Match ∨ Nonempty (q.Direct p.T p.d p.a p.η) := by
  rcases q.alternative (r.enough_room h size) r.enough r.range (r.length h)
      (F.bound r.primes r.multiple r.mass h) r.base r.square (F.volume.trans r.mass) with v|v
  · exact .inl (F.refine r.positive (fun i => (r.field i).trans r.small) v)
  exact .inr v

end Limits.Ready

end QIso.FlagRun

