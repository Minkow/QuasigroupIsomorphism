import Quasigroup.MatrixMeetSolver

/-! Return a state in the ambient matrix pair by listing just the generators of the reply. Compress the list by membership on the linear base. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.MatrixMeet
open Carry BlockTest Tensor Gluing Short Schreier Glue
universe u v w z
variable (B : Axis.{u})

section
variable {G : Type v} [Finite G]

def unpack : Reply G → State G
  | .no => none
  | .yes r S => some (r,(Set.toFinite S).toFinset.toList)

theorem unpack_eq (r : Reply G) : reply (unpack r) = r := by
  cases r with
  | no => rfl
  | yes g S =>
    have e : {x | x ∈ (Set.toFinite S).toFinset.toList} = S := by ext; simp
    exact congrArg (Reply.yes g) e
end

attribute [local instance] double

def paired := Sims.member (G := Pair B) (smallBase B) (Nat.card (Local B))

theorem paired_ok (g : Pair B) (S : List (Pair B)) :
    paired B g S = true ↔ g ∈ groupOf S :=
  Sims.decides le_rfl (smallOK B) g S

variable (T : Solver B) (S : List (Pair B)) (w : AddAut B.V)

def raw := Sims.push (groupOf S).subtype (unpack (query B T S w).reply.val)
def project := Soluble.shrink (paired B) (raw B T S w)

theorem projected : (reply (project B T S w)).Correct
    (fun g => g ∈ groupOf S ∧ g.1 * g.2⁻¹ = w) := by
  intro g
  rw [project,Soluble.shrink_eq (paired_ok B)]
  apply Sims.push_subtype _ (fun g => g.1 * g.2⁻¹ = w) _ g
  rw [unpack_eq]
  exact solved B T S w

theorem projected_short {g : Pair B} {L : List (Pair B)}
    (h : project B T S w = some (g,L)) : 2^L.length ≤ Nat.card (Pair B) :=
  Soluble.short_reply (paired_ok B) _ h

end QIso.MatrixMeet

