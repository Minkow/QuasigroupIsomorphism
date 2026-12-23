import Quasigroup.CyclicFieldData

/-! The selected submodule uses at most the input list size. The stored graph size bound is unconditional, including for an arbitrary generating list and degenerate action. -/
set_option autoImplicit false
namespace QIso.CyclicField
open CyclicScan Short Module
universe u v w
variable {G : Type u} [Group G] {X : Type v} [AddCommGroup X] [DistribMulAction G X]
    [DecidableEq X] [Fintype X] (S : List G) {x y : X}
set_option maxHeartbeats 540000

open FlagScan

theorem at_size (A : Deck X) (x : X) (gen : groupOf S = ⊤) :
    let D := atPoint S gen A x
    D.table.entries.length ≤ A.entries.length ∧ D.q ≤ D.table.entries.length ∧
    (D.rows.map fun r => r.points.card).sum ≤ D.table.entries.length^2 := by
  let C := listOf S A x
  letI := move S gen x
  letI := C.present
  letI := C.dec
  have n := C.size
  have h := cost S (point S x) C.entries
  rw [←n,←sq] at h
  refine ⟨bound S A x,?_,h⟩
  change (scan S (point S x) C.entries).length ≤ C.entries.length
  rw [scan_eq]
  exact short S _ _

omit [DecidableEq X] [Fintype X] in
theorem size (gen : groupOf S = ⊤) (A : Deck X) :
    let D := compute S gen A
    D.table.entries.length ≤ A.entries.length ∧ D.q ≤ D.table.entries.length ∧
    (D.rows.map fun r => r.points.card).sum ≤ D.table.entries.length^2 := by
  letI := A.dec
  letI := A.present
  exact at_size S A (first S A.entries) gen
end QIso.CyclicField

