import Quasigroup.MatrixMeetBase
import Quasigroup.MatrixMeetProjection

/-! Sift on the projected base, then on the original base. The kernel generators belong to the current subgroup and the same table lifts all projected answers. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.MatrixMeet
open Carry BlockTest Tensor Gluing Short Schreier Glue
universe u v w z
open Wiring
variable {I : Type v} (A : I → Axis.{u})
attribute [local instance] double
variable {d : ℕ}

variable [Fintype I]

def degree (i : I) := Nat.card (Local (A i)) + Nat.card (Globe A)

def lifts (i : I) (S : List (Both A)) :=
  Sims.lifter (atSlot A i) (smallBase (A i)) (base A) (degree A i) S

theorem lifts_ok (i : I) (S : List (Both A)) :
    Sims.Exact (lifts A i S) (atSlot A i) S :=
  Sims.lifter_exact _ _ _ le_rfl (smallOK _) (base_ok A) _

theorem degree_le (i : I) (v : Nat.card (Tuple A) ≤ 2^d) :
    degree A i ≤ 2*2^(2*d) := by
  have a := (slot_size A i).trans v
  rw [degree,Local,Globe,Nat.card_prod,Nat.card_prod,two_mul d,pow_add,two_mul]
  exact Nat.add_le_add (Nat.mul_le_mul a a) (Nat.mul_le_mul v v)

theorem kernel_bound (i : I) (S : List (Both A)) (v : Nat.card (Tuple A) ≤ 2^d) :
    (lifts A i S).kernel.length ≤ 4*d*(2*2^(2*d)) := by
  apply (Sims.kernel_length (atSlot A i) (smallBase (A i)) (base A) _ S).trans
  apply Nat.mul_le_mul _ (degree_le A i v)
  rw [smallLength,base_length]
  have h := dimensions_le A v
  have a : (A i).dim ≤ d :=
    (Finset.single_le_sum (f := fun j => (A j).dim) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)).trans h
  omega

theorem pair_size (v : Nat.card (Tuple A) ≤ 2^d) :
    Nat.card (Both A) ≤ 2^(2*d^2) := by
  have b := Copies.group_size A v
  rw [Both,Nat.card_prod,two_mul,pow_add,pow_two d]
  exact Nat.mul_le_mul b b

theorem projected_size (i : I) (v : Nat.card (Tuple A) ≤ 2^d) :
    Nat.card (Pair (A i)) ≤ 2^(2*d^2) := by
  refine le_trans ?_ (pair_size A v)
  let pad' (g : Pair (A i)) : Both A := (Function.update 1 i g.1, Function.update 1 i g.2)
  have a : Function.LeftInverse (atSlot A i) pad' := by
    intro g
    simp [atSlot,pad']
  exact Nat.card_le_card_of_injective _ a.injective

end QIso.MatrixMeet

