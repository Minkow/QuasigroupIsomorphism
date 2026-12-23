import Quasigroup.FlagRunPlan

/-! Only a completed diagonal call needs reverse corrections. The fallback choice supplies semantic totality. The proof works for every implementation of the required layer solvers. -/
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

namespace Task

def Need : Task s c e p → Type (max u v)
  | .normalize .. | .again .. => PUnit
  | .done q _ => q.stage.route.need

def reference : (v : Task s c e p) → v.Need
  | .normalize .. | .again .. => PUnit.unit
  | .done q _ => q.stage.route.slow

def execute : (v : Task s c e p) → v.Need → Command A
  | .normalize _ b,_ | .again _ b,_ => b.order
  | .done q v,k => .stop (s.send (q.stage.answer v k))

theorem payment (v : Task s c e p) (k : v.Need) : priced s p.budget (v.execute k) := by
  cases v with
  | normalize _ b | again _ b => exact b.tariff
  | done _ _ =>
    intro i h f u
    cases u

theorem result (v : Task s c e p) (k : v.Need) : exact s c e (v.execute k) := by
  cases v with
  | normalize _ b | again _ b => exact b.correct
  | done q v => exact stop (s.send_ok c e ⟨_,q.stage.answer_ok v k⟩)

theorem generators (v : Task s c e p) (k : v.Need)
    (h : Nat.card (Tuple A) ≤ 2^d) {u : Changes A} {L : List (Changes A)}
    (out : v.execute k = .stop (some (u,L))) : L.length ≤ d^2 := by
  cases v with
  | normalize _ b | again _ b =>
    simp only [execute,Branch.order] at out
    split at out <;> cases out
  | done q v =>
    rw [execute,Stack.Instruction.stop.injEq] at out
    exact Wiring.short _ _ h out

end Task

namespace Plan
variable (P : Plan A c e p)

abbrev Data := ∀ s, (P s).Need
def fallback : P.Data := fun s => (P s).reference

def script (D : P.Data) : Stack.Script (View A) (Changes A × List (Changes A)) :=
  fun s => (P s).execute (D s)

theorem cost (D : P.Data) :
    FlagBudget.Local p.budget (fun s => s.flags.record) (P.script D) :=
  fun s => (P s).payment (D s)

theorem spec (D : P.Data) :
    Stack.Exact (P.script D) Stack.represents (fun s => s.solution c e) :=
  fun s => (P s).result (D s)

end Plan

end QIso.FlagRun

