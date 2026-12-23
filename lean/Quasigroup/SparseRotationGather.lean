import Quasigroup.SparseRotationLabel

/-! Store one event for each actual point in a fiber. Counting the events recovers the entire integer string, including zeros at unoccupied positions. -/
set_option autoImplicit false
namespace QIso.SparseRotation
open Shifts
universe u v w t r
variable {R : Type u} [AddCommGroup R] [LinearOrder R] {Z : Type v} [LinearOrder Z]
set_option maxHeartbeats 620000

variable {X : Type w}

def gather (O : Finset X) (w : X → R) (f : X → Z) : Bag R Z :=
  O.val.map fun y => (w y,f y)

omit [AddCommGroup R] [LinearOrder R] [LinearOrder Z] in
theorem size (O : Finset X) (w : X → R) (f : X → Z) :
    (gather O w f).card = O.card := Multiset.card_map _ _

omit [AddCommGroup R] in
theorem count_gather (O : Finset X) (w : X → R) (f : X → Z) (j : R) (z : Z) :
    counts (gather O w f) j z = ∑ y ∈ O, if w y = j then if f y = z then 1 else 0 else 0 := by
  rw [counts,gather,Multiset.count_map,←Finset.filter_val]
  change (↑(O.filter fun y => (j,z) = (w y,f y)).card : ℤ) = _
  rw [←Finset.sum_boole]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Prod.mk.injEq,eq_comm (a := j),eq_comm (a := z),ite_and]

end QIso.SparseRotation

