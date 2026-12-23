import Quasigroup.OutputApply
import Quasigroup.LatinBuffered

/-! The public entry point for complete arrays. Failure of validation is separate from a mathematically negative answer. -/
set_option autoImplicit false
namespace QIso.Output
open Equiv Schreier Latin
variable {n : ℕ} {α : Type} (e : α ≃ Fin n)
open Input Short
variable (P Q : Table (Fin n))

inductive Task
  | iso
  | latin (mode : Mode)

structure Result where
  order : ℕ
  degree : ℕ
  calls : ℕ
  counts : Option (ℕ × ℕ)
  data : Data

def run [NeZero n] : Task → Result
  | .iso =>
    let s := Miller.Buffered.solve P Q
    ⟨n,n,1,some (s.nodes,s.leaves),record (Equiv.refl _) s.state⟩
  | .latin m => ⟨n,3*n,m.calls n,none,record (Mode.tagged n) (m.run P Q)⟩

def compute (k : Task) : Routine Result := fun {_} _ R S => run R S k

def solve (k : Task) (D E : Grid) := applyTo (compute k) D E

theorem accepted {D E : Grid} {k : Task} {r : Result} (u : solve k D E = .ok r) :
    ∃ (h : NeZero D.size) (R S : Table (Fin D.size)),
      grid R = D ∧ grid S = E ∧ @run D.size R S h k = r :=
  validated (compute k) u

theorem roundtrip [NeZero n] (k : Task) :
    solve k (grid P) (grid Q) = .ok (run P Q k) :=
  evaluate P Q (compute k)

end QIso.Output

