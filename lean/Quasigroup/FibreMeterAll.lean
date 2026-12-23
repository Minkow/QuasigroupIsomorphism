import Quasigroup.FibreMeterRequest
import Quasigroup.StateImage

/-! A charged search over a generated group. All entries and all pivot subproblems refer to this group. The ambient group may be larger. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreMeter
open Short Schreier Glue Records FibreLink
universe u
variable {G I J : Type u} [Group G]
set_option maxHeartbeats 3800000
set_option synthInstance.maxSize 21000
set_option synthInstance.maxHeartbeats 370000
open FibreAction
variable [Finite I] [Finite J] [Finite G] {r : Rate} {l : Limits} {R : FibreLink.Matrix G I J}

structure Task (R : FibreLink.Matrix G I J) (l : Limits) (r : Rate) where
  cap : l.Bounds G I J
  item : Item G I J r
  ok : R.Sound (erase item)
  colors : Colors G r l.slots

structure Evaluation (P : G → Prop) (l : Limits) (r : Rate) where
  state : State G
  correct : (reply state).Correct P
  spent : ℕ
  paid : (spent : ℝ) ≤ price l r

def Task.solve (q : Task R l r) (A : Board G) (based : A.Based)
    (S : List G) (all : groupOf S = ⊤) : Evaluation R.covers l r := by
  let T := shorten A q.item
  let B := cache T S
  have h : R.Sound (erase T) := Matrix.retained A (erase q.item) based q.ok
  have support : R.Supported S := fun _ _ _ _ => by rw [all]; exact Subgroup.mem_top _
  let u := walk T S h q.colors A based support B
  let z := Matrix.solve (erase T) h q.cap q.colors.palette S (member A)
    (member_iff A based) support
  have e : u.run = z.run := same T S h q.cap q.colors A based support B
  refine ⟨u.run.answer,?_,B.cost + u.total,charge T S B u q.cap ?_⟩
  · rw [e]
    intro g
    refine Iff.trans ?_ (z.correct g)
    exact ⟨fun w => ⟨by rw [all]; exact Subgroup.mem_top _,w⟩,And.right⟩
  rw [e]
  exact z.small

end QIso.FibreMeter

