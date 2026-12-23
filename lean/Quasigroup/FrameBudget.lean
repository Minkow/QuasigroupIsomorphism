import Quasigroup.FrameTrial
import Mathlib.Tactic.Linarith

/-! A uniform finite bound for the number of extra roots. Both
the field cost and the support cost have to be tracked. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue.Frame
open Module Finset
universe u v w s
variable {T : Type s} [Fintype T] {D : T → Trial.{u,v,w}}
    {e c z : ℕ}

/-- Here c bounds both log field size divided by z and the
combined support cost on that scale. -/
theorem Trial.Requirement.uniform {L : Trial.{u,v,w}} (Q : L.Requirement)
    (d : ℕ) (order : Nat.card L.k ≤ 2^d) (field : d ≤ c*z)
    (support : d * (finrank L.k Q.A + finrank L.k (L.V ⧸ Q.B)) ≤ c*z)
    (width : finrank L.k L.F ≤ e) :
    Q.charge ≤ 2^((e * (c+2*e*c))*z) := by
  refine (Q.price order le_rfl width).trans (Nat.pow_le_pow_right (by decide) ?_)
  calc
    _ = e * (d * (finrank L.k Q.A + finrank L.k (L.V ⧸ Q.B)) + 2*e*d) := by ring
    _ ≤ e * (c*z + 2*e*(c*z)) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add support (Nat.mul_le_mul_left _ field))
    _ = _ := by ring

def demand (e c z : ℕ) := 3*(e*(c+2*e*c))*z

theorem three (Q : Wish D) (few : Fintype.card T ≤ 3)
    (d : T → ℕ) (order : ∀ t, Nat.card (D t).k ≤ 2^(d t))
    (field : ∀ t, d t ≤ c*z)
    (support : ∀ t, d t * (finrank (D t).k (Q t).A +
        finrank (D t).k ((D t).V ⧸ (Q t).B)) ≤ c*z)
    (width : ∀ t, finrank (D t).k (D t).F ≤ e) :
    charge Q ≤ 2^(demand e c z) := by
  apply bound Q (fun _ => (e*(c+2*e*c))*z)
    (fun t => (Q t).uniform _ (order t) (field t) (support t) (width t))
  rw [sum_const,card_univ,smul_eq_mul,demand,← mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ few)

theorem room (enough : 3*(e*(c+2*e*c)) ≤ z) : demand e c z + 3 ≤ z^2+4 := by
  have h : demand e c z ≤ z*z := Nat.mul_le_mul_right _ enough
  rw [pow_two]
  omega

end QIso.Glue.Frame
