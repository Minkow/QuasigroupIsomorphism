import Supplement.Trace.Certificate

/-!
# Rejection on untrusted arrays

A successful stream identifies two actual tables whose grids are
precisely the input arrays. In particular no invalid input can receive
a positive certificate verdict.
-/
set_option autoImplicit false
namespace QIso.Supplement.Trace
open Input
variable {n : ℕ} {b : ℝ} {R : Table (Fin n) → Table (Fin n) → Reader}
  {p : Table (Fin n) → Table (Fin n) → Bits}
  {P : Table (Fin n) → Table (Fin n) → Prop}

def Checked (R : Table (Fin n) → Table (Fin n) → Reader)
    (p : Table (Fin n) → Table (Fin n) → Bits)
    (P : Table (Fin n) → Table (Fin n) → Prop) (b : ℝ) : Prop :=
  ∀ A B, Certificate (R A B) (p A B) (P A B) b

variable (h : Checked R p P b)
include h

theorem Checked.accept (D E : Grid) (s : Bits) :
    onGrids R D E s = some true ↔
      ∃ A B, grid A = D ∧ grid B = E ∧ s = p A B ∧ P A B := by
  rw [onGrids_iff]
  exact exists_congr fun A => exists_congr fun B =>
    and_congr Iff.rfl (and_congr Iff.rfl ((h A B).accept s))

theorem Checked.sound {D E : Grid} {s : Bits} (t : onGrids R D E s = some true) :
    (s.length : ℝ) ≤ b ∧ ∃ A B, grid A = D ∧ grid B = E ∧ P A B := by
  obtain ⟨A,B,a,u,rfl,v⟩ := (h.accept D E s).mp t
  exact ⟨(h A B).length,A,B,a,u,v⟩

theorem Checked.complete (D E : Grid) :
    (∃ s, onGrids R D E s = some true) ↔
      ∃ A B, grid A = D ∧ grid B = E ∧ P A B := by
  constructor
  · rintro ⟨s,t⟩
    exact (h.sound t).2
  rintro ⟨A,B,a,u,v⟩
  exact ⟨p A B,(h.accept D E _).mpr ⟨A,B,a,u,rfl,v⟩⟩

end QIso.Supplement.Trace
