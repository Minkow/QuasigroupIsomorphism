import Supplement.Verification.Reader
import Supplement.Trace.Certificate

/-!
# The final end-of-input test

The last unit pays for inspecting the verdict and the remaining suffix.
The charge is exact when the parser succeeds. A failed comparison can
only reduce it.
-/
set_option autoImplicit false
namespace QIso.Supplement.Verification
open Trace
universe u

structure Account (r : Reader) where
  meter : Meter
  bill : ℕ
  tracks : Tracks meter r bill

def finish (m : Meter) (s : Bits) : Bool × ℕ :=
  let t := m s
  ((match t.1 with | some [] => true | _ => false),t.2+1)

namespace Account
variable {r : Reader} (a : Account r)

def count := a.bill + 1

theorem verdict (s : Bits) : (finish a.meter s).1 = verify r s := by
  simp only [finish,a.tracks.erase,verify]
  cases r s with
  | none => rfl
  | some l => cases l <;> rfl

theorem upper (s : Bits) : (finish a.meter s).2 ≤ a.count :=
  Nat.add_le_add_right (a.tracks.upper s) _

theorem exact_charge {s : Bits} (ok : (finish a.meter s).1 = true) :
    (finish a.meter s).2 = a.count := by
  rw [a.verdict] at ok
  have eq : r s = some [] := by
    unfold verify at ok
    cases t : r s with
    | none => rw [t] at ok; contradiction
    | some l => cases l with
      | nil => rfl
      | cons _ _ => rw [t] at ok; contradiction
  exact congrArg (·+1) (a.tracks.exact_read s [] eq)

theorem checked {p : Bits} {P : Prop} {b : ℝ} (h : Certificate r p P b)
    (s : Bits) :
    ((finish a.meter s).1 = true ↔ s = p ∧ P) ∧
    (finish a.meter s).2 ≤ a.count ∧
    ((finish a.meter s).1 = true → (finish a.meter s).2 = a.count) :=
  ⟨by rw [a.verdict,h.accept],a.upper s,a.exact_charge⟩

def menu {I : Type u} {R : I → Reader} (f : ∀ i, Account (R i)) (l : List I) :
    Account (sequence R l) where
  meter := many (fun i => (f i).meter) l
  bill := (l.map fun i => (f i).bill).sum
  tracks := tracks_many (fun i => (f i).tracks) l

end Account
end QIso.Supplement.Verification
