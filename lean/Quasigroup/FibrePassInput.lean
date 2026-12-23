import Quasigroup.FibrePassFilters
import Quasigroup.BatchProbeBudget

/-! Pass the actual generators and original-row queries from a parent to both kinds of restriction. Neither operation calls a solver for the joint problem. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibrePass
open Glue Glue.Active Glue.Family Finset
universe u
variable {α O : Type u} [Fintype α] [Group O] {P : Table α} {V : Family P}
    {a k n : ℕ} {b : V.Names → ℝ} {C : Call V a b O}
set_option maxHeartbeats 2900000
set_option synthInstance.maxSize 15200
open Short Schreier Gluing.Patch
variable {X : Type u}

structure Input (C : Call V a b O) (X : Type u) (n k : ℕ) where
  keys : List C.H
  generate : groupOf keys = ⊤
  cap : BatchSlice.Cap C n k
  plan : BatchProbe.Plan C X (n^(k*a))

variable (t : Input C X n k) (r : C.H) (L : List C.H)

def rows (e : C.B.projected = coset r (groupOf L)) :
    Input (restrictRows r L e).next X n k where
  keys := subgroupList (groupOf L) L rfl
  generate := subgroup_gen _ rfl
  cap := BatchSlice.before t.cap _
  plan := BatchProbe.restrict t.plan _

def axis (e : C.D.unaryTest C.B = coset r (groupOf L)) :
    Input (restrictUnary r L e).next X n k where
  keys := subgroupList (groupOf L) L rfl
  generate := subgroup_gen _ rfl
  cap := BatchSlice.afterCut t.cap _
  plan := BatchProbe.unary t.plan _

theorem row_length (e : C.B.projected = coset r (groupOf L)) :
    (rows t r L e).keys.length = L.length := subgroup_length _ rfl

theorem axis_length (e : C.D.unaryTest C.B = coset r (groupOf L)) :
    (axis t r L e).keys.length = L.length := subgroup_length _ rfl

theorem scan (big : 2 ≤ n) (base : Fintype.card α ≤ n) (g : C.H) :
    BatchProbe.amount t.plan g ≤ n^(2*a+k*a) := by
  refine (BatchProbe.bound t.plan g).trans ?_
  rw [pow_add,pow_mul n 2]
  exact Nat.mul_le_mul_right _ ((V.lines _).trans (Nat.pow_le_pow_left
    ((Nat.add_le_add_right base 1).trans (RowCost.n_one big)) _))

end QIso.FibrePass

