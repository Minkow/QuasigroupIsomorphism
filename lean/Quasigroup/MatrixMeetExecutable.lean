import Quasigroup.MatrixMeetFaithful
import Quasigroup.JointFilterScan

/-! The matrix construction has exactly the same control flow as the executable filter. Only its comparison procedures and bases need instantiation. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.MatrixMeet
open Carry BlockTest Tensor Gluing Short Schreier Glue
universe u v w z
open Wiring
variable {I : Type v} (A : I → Axis.{u})
attribute [local instance] double
variable {d : ℕ}
variable [Fintype I] (T : ∀ i, Solver (A i))

def observe (i : I) : Changes A →* AddAut (A i).V where
  toFun g := g i
  map_one' := rfl
  map_mul' _ _ := rfl

theorem fold_eq (L : List I) (s : State (Both A)) :
    (scan A T L s).1 =
      JointFilter.fold (observe A) (lifts A) (fun i => project (A i) (T i)) (check A) L s := by
  induction L generalizing s with
  | nil => rfl
  | cons i L ih =>
    have e : step A T i s = JointFilter.visit (observe A i) (lifts A i)
        (project (A i) (T i)) (check A) s := by
      match s with
      | none => rfl
      | some (g,L) => rfl
    rw [scan,ih,e]
    rfl

theorem executes (s t : State (Changes A)) :
    intersect A T s t = Soluble.shrink (Wiring.member A)
      (JointFilter.compute (observe A) (lifts A) (fun i => project (A i) (T i))
        (check A) Finset.univ.toList s t) := by
  rw [intersect,joined,fold_eq]
  rfl

end QIso.MatrixMeet

