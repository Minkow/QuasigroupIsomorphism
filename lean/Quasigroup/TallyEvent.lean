import Quasigroup.TallyPairs

/-! Every source transition now has an instrumented response. Its retained list agrees exactly, and all proposals obey one uniform budget, independently of survival. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Follow.Tally
open Finset Geometry Agenda Equiv
universe u v w t
variable {α : Type u}
variable [Fintype α] {P Q : Table α} {H : Stage P} {K : Stage Q}
  {C D : Config P} {s : Stack.Scale} {n z k : ℕ} {p : Page H} {L : List (Page H)}
open Sweep Carry
variable (b : Setup α n z s) (e : Event n z C D k) (V : View C Q)
  {l : List Axis.{u}}

def request : Batch D Q := by
  cases e with
  | start => exact Batch.one V.start
  | pop => exact Batch.one V.pop
  | single _ _ i => exact single V i
  | rapid _ _ T => exact rapid V T
  | gap _ _ F => exact gap V F
  | pair _ _ W x y => exact pair V W x y
  | joint _ _ W small => exact joint V W small

theorem release (ambient : Fintype.card α ≤ n) :
    (request e V).release k = (respond ambient e V).branches := by
  cases e with
  | start => exact Batch.single _
  | pop => exact Batch.single _
  | single _ _ i hi => exact single_eq V i hi
  | rapid _ _ T => exact rapid_eq V T
  | gap _ _ F => exact gap_eq V F
  | pair _ _ W x y h => exact pair_eq V W x y h ambient
  | joint _ _ W small => exact joint_eq V W small

include b in
theorem good (ok : Certified V.sheet l (price n z)) (room : volume l ≤ 2*s.d) :
    (request e V).Good s l n z := by
  cases e with
  | start => exact Batch.one_good _ b.positive
  | pop => exact Batch.one_good _ b.positive
  | single _ _ i => exact single_good b V ok room i
  | rapid _ _ T h => exact rapid_good b V ok room T h
  | gap _ _ F => exact gap_good b V F
  | pair _ _ W x y => exact pair_good b V W x y ok room
  | joint _ _ W small => exact joint_good b V W small

end QIso.Follow.Tally

