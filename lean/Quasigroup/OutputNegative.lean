import Quasigroup.OutputMeaning
import Quasigroup.LatinRefute
import Quasigroup.RefuteBulk

/-! A common negative-answer theorem for all three tasks. The checker uses the two input tables and the submitted integer streams, with no coset computations. -/
set_option autoImplicit false
namespace QIso.Output
open Equiv Schreier Latin
variable {n : ℕ} {α : Type} (e : α ≃ Fin n)
open Input Short
variable (P Q : Table (Fin n))
open Refute
variable [NeZero n] (k : Task)

def list : Task → List (Query n)
  | .iso => [(P,Q)]
  | .latin m => m.queries P Q (0,0)

theorem count : (list P Q k).length = (run P Q k).calls := by
  cases k
  · rfl
  exact Mode.query_count _ _ _ _

theorem no_iff : No (list P Q k) ↔ (run P Q k).data = none := by
  cases k with
  | iso =>
    rw [list,run,Miller.Buffered.solve_eq]
    simp only [No,List.mem_singleton,forall_eq,record,Option.map_eq_none_iff,Miller.rejects]
  | latin m =>
    rw [list,Mode.no_output,run]
    simp only [record,Option.map_eq_none_iff]

def certificate := pack (list P Q k)

def accepts := Refute.check (list P Q k)

theorem certified : accepts P Q k (certificate P Q k) = true ↔ (run P Q k).data = none :=
  (all_test _).trans (no_iff P Q k)

theorem refuted {v : Bundle} (e : accepts P Q k v = true) :
    (run P Q k).data = none ∧ v.length = (run P Q k).calls :=
  ⟨(no_iff P Q k).mp (all_no e).1,(all_no e).2.symm.trans (count P Q k)⟩

theorem size : amount (certificate P Q k) ≤ (run P Q k).calls*((n+1)*n^(n.log2+1)) ∧
    ∀ w ∈ certificate P Q k, ∀ i ∈ w, i < 2^((n.log2+1)*2) := by
  rw [← count]
  exact ⟨Refute.bound _,Refute.range _⟩

end QIso.Output

