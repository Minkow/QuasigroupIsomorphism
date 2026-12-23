import Supplement.Trace.Stream
import Quasigroup.InputDecode
import Mathlib.Data.Real.Basic

/-!
# What it means to check a structural rejection record

The reader consumes the input exactly. On arrays, a decoding failure
returns none. A false verdict for a particular stream makes no assertion
about the existence of an isomorphism.
-/
set_option autoImplicit false
namespace QIso.Supplement.Trace
open Input
variable {n : ℕ} {r : Reader} {p : Bits} {P : Prop} {b : ℝ}

structure Certificate (r : Reader) (p : Bits) (P : Prop) (b : ℝ) : Prop where
  reads : Reads r p P
  length : (p.length : ℝ) ≤ b

namespace Certificate
variable (h : Certificate r p P b)
include h

theorem accept (s : Bits) : verify r s = true ↔ s = p ∧ P := h.reads.verify s

theorem complete : (∃ s, verify r s = true) ↔ P := by
  simp only [h.accept,exists_eq_left]

theorem sound {s : Bits} (a : verify r s = true) : P ∧ (s.length : ℝ) ≤ b := by
  obtain ⟨rfl,u⟩ := (h.accept s).mp a
  exact ⟨u,h.length⟩

theorem unique {s t : Bits} (a : verify r s = true) (d : verify r t = true) : s = t :=
  ((h.accept _).mp a).1.trans ((h.accept _).mp d).1.symm

theorem different {s : Bits} (e : s ≠ p) : verify r s = false :=
  Bool.eq_false_iff.mpr fun t => e ((h.accept _).mp t).1

end Certificate

variable (R : Table (Fin n) → Table (Fin n) → Reader)

def onGrids (D E : Grid) (s : Bits) : Option Bool :=
  (decode n D).bind fun A => (decode n E).bind fun B => some (verify (R A B) s)

theorem onGrids_iff (D E : Grid) (s : Bits) (v : Bool) :
    onGrids R D E s = some v ↔
    ∃ A B : Table (Fin n), grid A = D ∧ grid B = E ∧ verify (R A B) s = v := by
  simp only [onGrids,Option.bind_eq_some_iff,decode_iff,Option.some.injEq]
  constructor
  · rintro ⟨A,e,B,f,d⟩
    exact ⟨A,B,e,f,d⟩
  rintro ⟨A,B,e,f,d⟩
  exact ⟨A,e,B,f,d⟩

theorem malformed (D E : Grid) (s : Bits) :
    onGrids R D E s = none ↔ ¬ (Valid n D ∧ Valid n E) := by
  unfold onGrids
  by_cases u : Valid n D
  · rw [decode,dif_pos u,Option.bind_some]
    by_cases v : Valid n E
    · rw [decode,dif_pos v,Option.bind_some]
      exact iff_of_false (by simp) (fun h => h ⟨u,v⟩)
    rw [decode,dif_neg v]
    exact iff_of_true rfl fun h => v h.2
  rw [decode,dif_neg u]
  exact iff_of_true rfl fun h => u h.1

theorem on_tables (A B : Table (Fin n)) (s : Bits) :
    onGrids R (grid A) (grid B) s = some (verify (R A B) s) := by
  simp [onGrids,decode_grid]

end QIso.Supplement.Trace
