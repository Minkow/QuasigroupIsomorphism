import Quasigroup.LatinSix
import Quasigroup.LatinBuffered

/-! The three different comparisons of the six-element example follow from universal correctness and the independent witness and obstruction. No evaluation of the solver is used. -/
set_option autoImplicit false
namespace QIso.Latin
open Equiv Finset Miller Schreier Short Glue
universe u v w
variable {α : Type u}
  {P Q R : Table α} {n : ℕ}

namespace Six

theorem rejects_iso : (Miller.Buffered.solve source target).state = none := by
  rw [Miller.Buffered.solve_eq,Miller.rejects]
  rintro ⟨f,h⟩
  exact different ⟨f,f,f,h⟩

theorem rejects_isotopy : Mode.isotopy.run source target = none := by
  rw [Mode.run,Mode.solve_eq,Mode.isotopy_iff]
  exact different

theorem contains_swap : Mode.check (Mode.mainClass.run source target)
    (act (Equiv.swap 0 1) (fun _ => 1)) = true :=
  ((Mode.mainClass.run_spec source target).2.2 _).mpr same

theorem accepts_main : (Mode.mainClass.run source target).isSome = true := by
  have u := contains_swap
  cases e : Mode.mainClass.run source target with
  | none => rw [e] at u; contradiction
  | some => rfl

end Six

end QIso.Latin

