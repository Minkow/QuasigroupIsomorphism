import Quasigroup.LatinTotal
import Quasigroup.MillerBuffered

/-! The executable Latin square solver uses the same cached algorithm for each individual query and for the union of their answers. -/
set_option autoImplicit false
namespace QIso.Latin
open Equiv Finset Miller Schreier Short Glue
variable {n : ℕ} (P Q : Table (Fin n)) (a : Fin n × Fin n)
namespace Mode
variable (m : Mode) (C : Provider (Fin n))

def buffered (n : ℕ) : Provider (Fin n) where
  run P Q := (Miller.Buffered.solve P Q).state
  correct P Q := by rw [Miller.Buffered.solve_eq]; exact (classic n).correct P Q

theorem buffered_eq : buffered n = classic n := by
  have e : (fun P Q : Table (Fin n) => (Miller.Buffered.solve P Q).state) =
      (classic n).run := by
    funext R S
    rw [Miller.Buffered.solve_eq]
    rfl
  unfold buffered classic
  congr 1

def run [NeZero n] := m.solve P Q (0,0) (buffered n)

theorem run_eq [NeZero n] : m.run P Q = m.solve P Q (0,0) (classic n) := by
  rw [run,buffered_eq]

theorem run_spec [NeZero n] : m.Specification P Q (m.run P Q) :=
  m.correct P Q _ _

end Mode

end QIso.Latin

