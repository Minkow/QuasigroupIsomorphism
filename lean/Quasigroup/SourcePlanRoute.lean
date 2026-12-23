import Quasigroup.SourcePlanWalk
import Quasigroup.SourcePlanScale

/-! Start at the generated one-point stage with an empty book. The fuel uses only the bit length of the original order and the fixed coefficient. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.SourcePlan
open Finset Geometry
universe u v
set_option maxHeartbeats 1450000
set_option synthInstance.maxSize 14200
set_option synthInstance.maxHeartbeats 260000
open Agenda Geometry.Stage Geometry.ZScale
variable {α : Type u} [Fintype α] {P : Table α}
  {H : Stage P} {s : Stack.Scale} {n z : ℕ} {p : Page H}
  {C D : Config P} {k : ℕ}
variable {K : Stage P} {L : List (Page H)}

def build (P : Table α) (b : Setup α n z s) (x : α) :
    {r : Route n z (Agenda.initial P x) // r.length < Stack.fuel coeff n} := by
  let a := Setup.standard b.ready b.ambient (le_refl coeff)
  let h := initial_proper P a x
  refine walk a (Agenda.initial P x) .nil h (Stack.fuel coeff n) ?_
  have u := Stack.initial_budget ((Agenda.initial P x).state h) rfl
  have t := Stack.enough_fuel (s := Stack.parameters b.ready coeff)
    (a := coeff) b.positive a.d_eq (le_refl _)
  refine u.trans_lt (lt_of_le_of_lt ?_ t)
  unfold Stack.cap
  linarith [(Stack.parameters b.ready coeff).dpos]

theorem capped (b : Setup α n z s)
    (r : {r : Route n z C // r.length < Stack.fuel coeff n}) :
    r.val.length+1 ≤ n^4 :=
  Nat.le_trans r.property (fuel_le b.ready)

theorem length_le (P : Table α) (b : Setup α n z s) (x : α) :
    (build P b x).val.length+1 ≤ n^4 :=
  capped b (build P b x)

end QIso.SourcePlan

