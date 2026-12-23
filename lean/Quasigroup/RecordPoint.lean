import Quasigroup.RecordProcedures
import Quasigroup.StateTest

/-! A point comparison by orbit traversal. The capacity can be
supplied either by the explicit position size or by the group order. -/
set_option autoImplicit false
namespace QIso.Records
open Short Schreier Glue
universe u v w
variable {G : Type u} [Group G]
variable {X : Type v} [MulAction G X]

variable [DecidableEq X] (b : ℕ) (r : G) (S : List G) (x y : X)

def comparePoint : State G :=
  shift r (findState S (Position.fixes x) (fun g => decide (r • g • x = y)) b)

theorem compare_correct (cap : Small (groupOf S) (stabilizes x) b) :
    (reply (comparePoint b r S x y)).Correct (point r S x y).accepts := by
  have h := findState_correct S (Position.fixes x) (fun g => decide (r • g • x = y)) b
    (P := fun g => r • g • x = y) (Position.fixes_ok x)
    (fun _ _ => decide_eq_true_iff) (fun a _ ha g _ => by
      change r • g • x = y ↔ (a⁻¹*g) • x = x
      rw [mul_smul,inv_smul_eq_iff,←ha,(MulAction.injective r).eq_iff]) cap
  intro g
  rw [comparePoint,shift_eq,← h]
  change _ ↔ r⁻¹*g ∈ groupOf S ∧ r • (r⁻¹*g) • x = y
  rw [mul_smul,smul_inv_smul]
  exact Iff.rfl

omit [DecidableEq X] in
theorem by_points [Finite X] (cap : Nat.card X ≤ b) :
    Small (groupOf S) (stabilizes x) b := by
  refine by_values (fun g : G => g • x) cap ?_
  intro g _ t _ e
  change g • x = t • x at e
  change (t⁻¹*g) • x = x
  rw [mul_smul,e,inv_smul_smul]

theorem by_order [Finite G] (cap : Nat.card G ≤ b) (K : Subgroup G) :
    Small (groupOf S) K b := by
  refine by_values id cap ?_
  intro a _ t _ e
  change a = t at e
  rw [e,inv_mul_cancel]
  exact K.one_mem

end QIso.Records
