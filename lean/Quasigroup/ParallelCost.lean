import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Quasigroup.ParallelGraph

/-! The full degree after one layer is additive in the primary
orders. This estimate includes rows with periods and repeated
indices in the signed relations. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Shifts
universe u v w r s t l
variable {G : Type u} [Group G] {A : Type v} [AddCommGroup A]
  {I : Type w} {R : Type r} [AddCommGroup R] {Z : Type s}

namespace Action
variable (P : Action G I A R)
variable {K : Type t} {B : K → Type l} [∀ k, AddCommGroup (B k)]
    (φ : ∀ k, R →+ B k)

variable [Finite I] [Fintype K] [∀ k, Finite (B k)]

instance : Finite (P.Points φ) := inferInstanceAs
  (Finite (I ⊕ (Σ k, (P.reduce (φ k)).Axis)))

theorem degree :
    Nat.card (P.Points φ) ≤ Nat.card I + (Nat.card I)^8 * ∑ k, Nat.card (B k) := by
  rw [Points,Nat.card_sum,Nat.card_sigma,Finset.mul_sum]
  exact Nat.add_le_add_left (Finset.sum_le_sum (fun k _ => (P.reduce (φ k)).axis_count)) _

end Action
end QIso.Shifts
