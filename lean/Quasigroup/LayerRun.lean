import Quasigroup.CallFilter
import Quasigroup.CallSplit
import Quasigroup.LeafCases

/-! In a run, the flag is true exactly in the phase following
projection. A unary restriction restarts in the first phase. Both
children of a split already have a lift on each row. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Glue.Family
open Finset Active Factors
universe u
variable {α O : Type u} [Fintype α] [Group O] {P : Table α} {V : Family P}
    {a : ℕ} {b : V.Names → ℝ}

namespace Call

inductive Run : (C : Call V a b O) → Bool → ℕ → Reply C.H → Prop
  | noBase {C : Call V a b O} (empty : ¬ C.B.projected.Nonempty) : Run C false 1 .no
  | project {C : Call V a b O} (p : C.BasePass) {n : ℕ} {w : Reply p.next.H}
      (child : Run p.next true n w) :
      Run C false (n+1) (w.send p.s.W.subtype p.s.r)
  | unit {C : Call V a b O} (m : C.Ready) (done : C.activeSize = 1)
      (S : Set C.H) (gen : Subgroup.closure S = ⊤) : Run C true 1 (.yes 1 S)
  | leaf {C : Call V a b O} (m : C.Ready) (pos : 1 < C.activeSize) (full : C.A.Full)
      (endCase : entire C.K) {w : Reply C.H}
      (evidence : (C.terminal m full endCase).Return w) : Run C true 1 w
  | noUnary {C : Call V a b O} (m : C.Ready) (pos : 1 < C.activeSize)
      (bad : ¬ C.A.Full) (empty : ¬ (C.D.unaryTest C.B).Nonempty) : Run C true 1 .no
  | unary {C : Call V a b O} (m : C.Ready) (pos : 1 < C.activeSize)
      (bad : ¬ C.A.Full) (p : C.UnaryPass) {n : ℕ} {w : Reply p.next.H}
      (child : Run p.next false n w) :
      Run C true (n+1) (w.send p.s.W.subtype p.s.r)
  | noTop {C : Call V a b O} (s : C.Split) (pos : 1 < C.activeSize)
      (proper : ¬entire C.K) {n : ℕ} (first : Run s.top true n .no) :
      Run C true (n+1) .no
  | both {C : Call V a b O} (s : C.Split) (pos : 1 < C.activeSize)
      (proper : ¬entire C.K) {m n : ℕ} (r : C.H) (ok : s.top.ok (s.q r))
      (S : Set s.Q) (first : Run s.top true m (.yes (s.q r) S))
      {w : Reply (s.bottom r ok).H} (second : Run (s.bottom r ok) true n w) :
      Run C true (m+n+1) (w.send (s.L.preimage C.B).subtype r)

variable {C : Call V a b O} {phase : Bool} {n : ℕ} {w : Reply C.H}

theorem Run.correct (run : C.Run phase n w) : w.Correct C.ok := by
  induction run with
  | noBase empty => exact Reply.rejected.mpr (empty_before _ empty)
  | project p _ ih => exact ih.send _ _ p.s.solutions
  | @unit C m done S gen =>
    intro g
    change _ ↔ (1 : C.H)⁻¹*g ∈ Subgroup.closure S
    rw [gen]
    exact ⟨fun _ => Subgroup.mem_top _,fun _ => C.trivial m done g⟩
  | leaf _ _ _ _ d => exact d.correct
  | noUnary _ _ _ empty => exact Reply.rejected.mpr (empty_unary _ empty)
  | unary _ _ _ p _ ih => exact ih.send _ _ p.s.solutions
  | noTop s _ _ _ ih => exact Reply.rejected.mpr (s.no_top (Reply.rejected.mp ih))
  | both s _ _ r ok _ _ _ _ ih => exact ih.send _ _ (s.solutions r ok)

end Call
end QIso.Glue.Family
