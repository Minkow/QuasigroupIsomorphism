import Quasigroup.FibrePassRequest

/-! Lift answers to the two projected problems. The source list acquires at most one copy of all individual axes. The compactness requirement belongs only to the projected answer. -/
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
variable (t : Input C X n k)

structure Result (C : Call V a b O) (i : Mode) where
  sectionMap : FibreLift.Section C.proj
  state : State C.G
  correct : (reply state).Correct (fun x => x ∈ projected C i)
  compact : 2^FibreLift.width state ≤ Nat.card C.G

variable {i : Mode} (u : Result C i)

def data (s : FibreLift.Section C.proj) (i : Mode) : FibreLift.Data C.proj (target C i) :=
  match i with
  | .base => FibreLift.base s C.D C.B
  | .unary => FibreLift.unary s C.localRows C.moves (BatchProbe.test t.plan)

def restore := FibreLift.restore (data t u.sectionMap i) u.state u.correct

theorem valid : (reply (restore t u)).Correct (fun x => x ∈ target C i) :=
  FibreLift.restored _ _ _

theorem width :
    FibreLift.width (restore t u) ≤ FibreLift.width u.state + Nat.card V.Names * n^k := by
  apply FibreLift.width_le
  cases i with
  | base => exact FibreLift.base_length u.sectionMap C.D C.B t.cap
  | unary =>
    exact FibreLift.unary_length u.sectionMap C.localRows C.moves
      (BatchProbe.test t.plan) t.cap

theorem short (base : Fintype.card α ≤ n) :
    FibreLift.width (restore t u) ≤ Nat.log2 (Nat.card C.G) + n*n^k := by
  apply (width t u).trans
  refine Nat.add_le_add ?_ (Nat.mul_le_mul_right _ (V.index_count.trans base))
  have d := lt_of_le_of_lt u.compact (Nat.lt_log2_self (n := Nat.card C.G))
  have e := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp d
  omega

end QIso.FibrePass

