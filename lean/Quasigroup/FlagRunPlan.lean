import Quasigroup.FlagRunSupport
import Quasigroup.ShearPlanStage

/-! Distinguish normalization steps from calls on the diagonal. A call uses the filtered route of the current flags. The terminal quotient stays attached to its construction even if it produces another split. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FlagRun
open Carry Wiring Shifts FlagFrame FlagShear Short Schreier Glue
universe u v w z
variable {I : Type v} {A : I → Axis.{u}} {X : Type (max u v)} {Z : Type z}
    [MulAction (Changes A) X] [Fintype X] {d n m T a : ℕ} {η τ : ℝ}
variable [Fintype I]
variable {p : Limits} {s : View A} {c e : X → Z}

structure Call (s : View A) (c e : X → Z) (p : Limits) where
  normal : FlagBudget.Normal p.budget s.flags.record
  ready : p.Ready A (Nat.card X)

namespace Call
variable (q : Call s c e p)

def stage : EndStage (s.board c e) s.flags.diagonal p.n
    (Nat.clog 2 (FlagBudget.height s.flags.record)) :=
  ShearPlan.stage s.flags.filtered q.ready.square q.ready.multiple (s.board c e)
    s.flags.onto s.flags.first

theorem limit : q.stage.route.last.degree + 1 ≤ 2^p.cap :=
  (ShearPlan.limit s.flags.filtered q.ready.square q.ready.multiple (s.board c e)
    s.flags.onto s.flags.first q.ready.input).trans
      (Nat.pow_le_pow_right (by decide) (q.ready.span q.normal))

end Call

inductive Task (s : View A) (c e : X → Z) (p : Limits) where
  | normalize (bad : ¬FlagBudget.Normal p.budget s.flags.record) (b : Branch s c e p.budget)
  | again (q : Call s c e p) (b : Branch s c e p.budget)
  | done (q : Call s c e p) (v : q.stage.Direct p.T p.d p.a p.η)

abbrev Plan (A : I → Axis.{u}) [MulAction (Changes A) X]
    (c e : X → Z) (p : Limits) := ∀ s : View A, Task s c e p

theorem task (r : p.Ready A (Nat.card X)) (s : View A) (c e : X → Z) :
    Nonempty (Task s c e p) := by
  by_cases h : FlagBudget.Normal p.budget s.flags.record
  · let q : Call s c e p := ⟨h,r⟩
    rcases r.cases_of h q.stage q.limit with b|v
    · exact ⟨.again q (Classical.choice (Branch.available b))⟩
    exact ⟨.done q (Classical.choice v)⟩
  exact ⟨.normalize h (Classical.choice (Branch.available (s.flags.ready_or_divide.resolve_left h)))⟩

def plan (r : p.Ready A (Nat.card X)) (c e : X → Z) : Plan A c e p :=
  fun s => Classical.choice (task r s c e)

end QIso.FlagRun

