import Quasigroup.FlagRunBranch

/-! Encode a branch as a stack instruction. Empty proposal lists terminate with rejection. A single proposal stays a genuine charged step. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FlagRun
open Carry Wiring Shifts FlagFrame FlagShear Short Schreier Glue
universe u v w z
variable {I : Type v} {A : I → Axis.{u}} {X : Type (max u v)} {Z : Type z}
    [MulAction (Changes A) X] [Fintype X] {d n m T a : ℕ} {η τ : ℝ}
variable [Fintype I]

abbrev Command (A : I → Axis.{u}) := Stack.Instruction (View A) (Changes A × List (Changes A))

def priced (s : View A) (τ : ℝ) (cmd : Command A) :=
  ∀ k (p : 0 < k) f, cmd = .fork k p f → ∀ i, ∃ t,
    FlagBudget.Move τ s.flags.record (f i).flags.record t ∧ Real.logb 2 k ≤ t

def exact (s : View A) (c e : X → Z) (cmd : Command A) :=
  ∀ g, s.solution c e g ↔ cmd.means Stack.represents (fun y => y.solution c e) g

variable {s : View A} {c e : X → Z}
namespace Branch
variable (b : Branch s c e τ)

def order : Command A := if v : 0 < b.list.card then .fork _ v b.child else .stop none

theorem tariff : priced s τ b.order := by
  intro k h f u i
  unfold order at u
  split at u
  · cases u
    exact ⟨_,b.step,b.count h⟩
  contradiction

theorem correct : exact s c e b.order := by
  intro g
  rw [b.whole,order]
  split
  · rfl
  · rename_i h
    rw [Stack.Instruction.means]
    exact ⟨fun ⟨i,_⟩ => (h (Nat.zero_le i.val |>.trans_lt i.isLt)).elim,
      fun ⟨y,v,_⟩ => (List.not_mem_nil v).elim⟩

end Branch

omit [Fintype X] [Fintype I] in
theorem stop {r : State (Changes A)}
    (m : (reply r).Correct (s.solution c e)) : exact s c e (.stop r) := by
  intro g
  rw [m,Stack.Instruction.means]
  cases r with
  | none => simp [reply,Reply.denotes]
  | some v => simp [Stack.represents]

end QIso.FlagRun

