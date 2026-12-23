import Quasigroup.RefuteStream

/-! The checker never calls the solver or the rule selector. It verifies a local contradiction, a forced product, or a complete split. A forced reuse of a target image closes the current subtree immediately. -/
set_option autoImplicit false
namespace QIso.Refute
open Miller Equiv Finset
universe u v
variable {α : Type u} {n k b : ℕ}
variable [DecidableEq α] {x y : α} {f : Perm α}
  (d : Miller.Order α) (P Q : Table α) (s : Partial α)

variable (next : Partial α → Parser α)

def enter (fresh : x ∉ s.keys) (y : α) : Parser α :=
  if h : y ∉ s.used then next (s.put fresh h) else some

def command : Token α → Parser α
  | .clash => fun w => if s.consistent P Q then none else some w
  | .force i j =>
    if i ∈ s.keys ∧ j ∈ s.keys then
      if h : P.mul i j ∉ s.keys then
        enter s next h (Q.mul (s.imageAt i) (s.imageAt j))
      else fun _ => none
    else fun _ => none
  | .split i =>
    if h : i ∉ s.keys then all (enter s next h) d.list else fun _ => none

def read : ℕ → Partial α → Parser α
  | 0,_,_ => none
  | _+1,_,[] => none
  | k+1,t,a::w => command d P Q t (read k) a w

def checked (l : ℕ) (w : Code α) : Bool :=
  match read d P Q (l+1) (Partial.empty α) w with
  | some [] => true
  | _ => false

theorem checked_iff (l : ℕ) (w : Code α) :
    checked d P Q l w = true ↔ read d P Q (l+1) (Partial.empty α) w = some [] := by
  unfold checked
  split
  · rename_i h
    exact iff_of_true rfl h
  · rename_i h
    exact iff_of_false (by decide) h

end QIso.Refute

