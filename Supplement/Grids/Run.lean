import Supplement.Grids.Validate
import Supplement.Verification.Account
import Supplement.AllOrders.Output

/-!
# Gating the table search and the record reader

A malformed pair has no verdict. In particular a valid pair with an
empty isomorphism coset and an invalid pair have distinct search results.
The array tests run once, before the engine is applied.
-/
set_option autoImplicit false
namespace QIso.Supplement.Grids
open Input Trace Verification AllOrders
variable {n : ℕ} {α A : Type}

abbrev Engine (n : ℕ) (α : Type) := Table (Fin n) → Table (Fin n) → α × ℕ

def run (f : Engine n α) (D E : Grid) : Option α × ℕ :=
  let t := pair n D E
  if ok : t.ok then
    let h := (pair_spec D E).correct.mp ok
    let r := f (make D h.1) (make E h.2)
    (some r.1,t.spent+r.2)
  else (none,t.spent)

def search (o : Table (Fin n) → Table (Fin n) → Output A) :=
  run fun P Q => let z := o P Q; (z.state,z.count)

def inspect (m : Table (Fin n) → Table (Fin n) → Meter) (D E : Grid) (s : Bits) :=
  run (fun P Q => finish (m P Q) s) D E

variable (f : Engine n α) {D E : Grid}

theorem invalid (h : ¬ (Valid n D ∧ Valid n E)) :
    run f D E = (none,(pair n D E).spent) := by
  unfold run
  rw [dif_neg (mt (pair_spec D E).correct.mp h)]

theorem valid (h : Valid n D ∧ Valid n E) :
    run f D E =
      (some (f (make D h.1) (make E h.2)).1,2*cost n+(f (make D h.1) (make E h.2)).2) := by
  have e := (pair_spec D E).correct.mpr h
  unfold run
  rw [dif_pos e,(pair_spec D E).full e]

theorem on_tables (P Q : Table (Fin n)) :
    run f (grid P) (grid Q) = (some (f P Q).1,2*cost n+(f P Q).2) := by
  have same (T : Table (Fin n)) : make (grid T) (valid_grid T) = T := by
    have e := decode_grid T
    rw [decode,dif_pos (valid_grid T)] at e
    exact Option.some.inj e
  rw [valid f ⟨valid_grid P,valid_grid Q⟩,same,same]

theorem none_iff : (run f D E).1 = none ↔ ¬ (Valid n D ∧ Valid n E) := by
  constructor
  · intro t h
    rw [valid f h] at t
    contradiction
  intro h
  rw [invalid f h]

theorem some_iff (x : α) : (run f D E).1 = some x ↔
    ∃ P Q : Table (Fin n), grid P = D ∧ grid Q = E ∧ (f P Q).1 = x := by
  constructor
  · intro t
    have v := not_not.mp (mt (none_iff f).mpr (by rw [t]; simp))
    rw [valid f v] at t
    exact ⟨_,_,grid_make v.1,grid_make v.2,Option.some.inj t⟩
  rintro ⟨P,Q,rfl,rfl,a⟩
  rw [on_tables]
  exact congrArg some a

end QIso.Supplement.Grids
