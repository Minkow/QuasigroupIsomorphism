import Supplement.Trace.Length
import Supplement.Colors.Leaves

/-!
# The same binary record works before and after retaining the issuing vertex

The terminal test changes. Neither the branching instructions nor the
two terminal tags change.
-/
set_option autoImplicit false
namespace QIso.Supplement.Trace
open Stack Colors
universe u v
variable {X : Type u} {Y : Type v} {D : Script X Y} {w : X → ℝ}

theorem retained_size (s : Sized D w) : Sized (tagged D) w := by
  refine ⟨s.nonneg,fun x => ?_⟩
  have step (b : Instruction X Y) (e : D x = b) :
      (retain D x b e).decreases w x := by
    have q := s.falls x
    rw [e] at q
    cases b with
    | stop a => cases a <;> trivial
    | fork k a c => exact q
  exact step (D x) rfl

private def record {Z : Type v} (f : X → Bits) (b : Instruction X Z) : Bits :=
  match b with
  | .stop s => [false,s.isSome]
  | .fork k _ c => fork k ++ (List.finRange k).flatMap fun i => f (c i)

theorem retained_code (D : Script X Y) (n : ℕ) (x : X) :
    code (tagged D) n x = code D n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have step (b : Instruction X Y) (e : D x = b) :
        record (code (tagged D) n) (retain D x b e) = record (code D n) b := by
      cases b with
      | stop a => cases a <;> rfl
      | fork k a c => simp only [retain,record,ih]
    exact step (D x) rfl

end QIso.Supplement.Trace
