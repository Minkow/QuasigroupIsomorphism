import Quasigroup.InputDecode
import Quasigroup.OutputImages

/-! Validate each array once in the common entry point shared by the solver, the certificate producer and the independent verifier. -/
set_option autoImplicit false
namespace QIso.Output
open Equiv Schreier Latin
variable {n : ℕ} {α : Type} (e : α ≃ Fin n)
open Input Short
variable (P Q : Table (Fin n))
variable {β : Type}

abbrev Routine (β : Type) := ∀ {n : ℕ} [NeZero n], Table (Fin n) → Table (Fin n) → β

variable (op : Routine β)

def compareAt (n : ℕ) [NeZero n] (D E : Grid) : Except String β :=
  match decode n D, decode n E with
  | none, _ => .error "Invalid source table."
  | _, none => .error "Invalid target table."
  | some R, some S => .ok (op R S)

def solveAt (n : ℕ) (D E : Grid) : Except String β :=
  if h : n = 0 then .error "The order must be positive."
  else
    letI : NeZero n := ⟨h⟩
    if n ≠ E.size then .error "The orders differ."
    else compareAt op n D E

def applyTo (D E : Grid) := solveAt op D.size D E

theorem validated {D E : Grid} {r : β} (u : applyTo op D E = .ok r) :
    ∃ (h : NeZero D.size) (R S : Table (Fin D.size)),
      grid R = D ∧ grid S = E ∧ @op D.size h R S = r := by
  unfold applyTo solveAt at u
  split at u
  · contradiction
  rename_i e
  letI : NeZero D.size := ⟨e⟩
  split at u
  · contradiction
  unfold compareAt at u
  cases l : decode D.size D <;> cases t : decode D.size E <;>
    rw [l,t] at u <;> try contradiction
  exact ⟨⟨e⟩,_,_,decode_iff.mp l,decode_iff.mp t,Except.ok.inj u⟩

theorem evaluate [NeZero n] :
    applyTo op (grid P) (grid Q) = .ok (op P Q) := by
  rw [applyTo,(valid_grid P).1]
  simp only [solveAt,(valid_grid Q).1,dif_neg (NeZero.ne n),ne_eq,
    not_true,if_false,compareAt,decode_grid]

end QIso.Output

