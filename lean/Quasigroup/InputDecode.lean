import Quasigroup.InputGrid
import Quasigroup.LatinOrigins

/-! Every finite input table round-trips. Conversely every accepted array is exactly the array of the returned table. -/
set_option autoImplicit false
namespace QIso.Input
open Equiv
variable {n : ℕ}
variable {D : Grid} {P Q : Table (Fin n)}

theorem decode_grid (P : Table (Fin n)) : decode n (grid P) = some P := by
  rw [decode,dif_pos (valid_grid P)]
  apply congrArg some
  apply Latin.table_ext
  funext i j
  exact Fin.ext (value P i j)

theorem grid_make (h : Valid n D) : grid (make D h) = D := by
  have x (i : ℕ) (u : i < D.size) : i < n := u.trans_eq h.1
  apply Array.ext (Array.size_ofFn.trans h.1.symm)
  intro i p q
  let a : Fin n := ⟨i,x i q⟩
  have eq : row D a = D[i] := by
    change (D[i]?).getD #[] = _
    rw [Array.getElem?_eq_getElem q]
    rfl
  rw [Array.getElem_ofFn,← eq]
  apply Array.ext (Array.size_ofFn.trans (h.2.1 a).symm)
  intro j u v
  rw [Array.getElem_ofFn]
  change ((row D a)[j]?).getD n = _
  rw [Array.getElem?_eq_getElem v]
  rfl

theorem decode_iff : decode n D = some P ↔ grid P = D := by
  constructor
  · intro e
    unfold decode at e
    split at e
    · rename_i h
      obtain rfl := Option.some.inj e
      exact grid_make h
    contradiction
  rintro rfl
  exact decode_grid _

theorem failure : decode n D = none ↔ ¬ ∃ P : Table (Fin n), grid P = D := by
  rw [← Option.not_isSome_iff_eq_none,Option.isSome_iff_exists]
  exact not_congr (exists_congr fun _ => decode_iff)

end QIso.Input

