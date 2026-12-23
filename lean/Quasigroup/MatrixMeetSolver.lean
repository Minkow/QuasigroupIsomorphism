import Quasigroup.MatrixMeetAction
import Quasigroup.JointClassification

/-! Use the one-test recursion. The smaller exponent comes from charging the two actual tensor slots rather than the size of the faithful base. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.MatrixMeet
open Carry BlockTest Tensor Gluing Short Schreier Glue
universe u v w z
variable (B : Axis.{u})

abbrev Solver := ∀ H : Subgroup (Pair B), (problem B H).Input → (problem B H).Charged

theorem twice (H : Subgroup (Pair B)) : (problem B H).Fits (2*B.dim) := by
  have t := Nat.le_mul_of_pos_left B.dim (by decide : 0 < 2)
  exact ⟨(fits B H).1.trans t,(fits B H).2.trans t⟩

def elementary : Solver B := fun H s =>
  Problem.directRun (m := 2*B.dim) (k := 40*B.dim)
    (fun Q _ t _ _ _ => Q.directOrbit t) (problem B H) (track B H) s (twice B H)

def structural {c : ℕ} (h : Problem.ClassicalFacts.{u,u,u} c) : Solver B :=
  fun H s => h.solve s (twice B H) (track B H)

theorem allowance (H : Subgroup (Pair B)) :
    (problem B H).allowance ≤ (Nat.card B.V)^10 := by
  apply (Direct.cap B.prime.two_le (fits B H).1 (fits B H).2).trans
  have t : max 1 B.dim ≤ Nat.card B.V := by
    refine max_le Nat.card_pos ?_
    rw [B.size]
    exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left B.prime.two_le _)
  rw [Nat.mul_comm 8,pow_mul,←B.size,show 10 = 2+8 by decide,pow_add]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left t _)

def query (T : Solver B) (S : List (Pair B)) (w : AddAut B.V) :=
  T (groupOf S) ⟨internal S,internal_all S⟩ (goal B w)

theorem calls (T : Solver B) (S : List (Pair B)) (w : AddAut B.V) :
    (query B T S w).calls ≤ (Nat.card B.V)^10 :=
  (query B T S w).within.trans (allowance B _)

theorem solved (T : Solver B) (S : List (Pair B)) (w : AddAut B.V) :
    (query B T S w).reply.val.Correct
      (fun g : groupOf S => g.val.1 * g.val.2⁻¹ = w) :=
  fun g => (equation B _ g w).symm.trans ((query B T S w).reply.property g)

end QIso.MatrixMeet

