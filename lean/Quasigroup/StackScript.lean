import Quasigroup.StackCount
import Quasigroup.StackCorrect
import Quasigroup.StackMove

/-! A locally checked script needs no call tree, height witness, path records, or estimate of the number of joint extensions. -/
set_option autoImplicit false
namespace QIso.Stack
open Finset
universe u v w
variable {X : Type u} {Y : Type v} {Z : Type w}

variable {D : Script X Y} {w : X → ℝ} {rel : Y → Z → Prop} {good : X → Z → Prop}
  {x : X} {n k : ℕ}

variable {s : Scale} {A B : State s}

noncomputable def cap (s : Scale) := initial s + s.d + 1

noncomputable def weight : Option (State s) → ℝ
  | none => cap s
  | some A => A.budget

theorem initial_pos (s : Scale) : 0 ≤ initial s := by
  have a := s.rate_pos
  have b := s.zpos
  unfold initial
  positivity

theorem cap_pos (s : Scale) : 0 ≤ cap s := by
  unfold cap
  linarith [initial_pos s,s.dpos]

theorem weight_nonneg (p : Option (State s)) : 0 ≤ weight p := by
  cases p with
  | none => exact cap_pos s
  | some A => exact A.nonneg

inductive Local (s : Scale) (k : ℕ) : Option (State s) → Option (State s) → Prop
  | beginHere (B : State s) (fresh : B.stack = []) (price : Real.logb 2 k ≤ s.d) :
      Local s k none (some B)
  | progress (A B : State s) (step : Move s A.x A.stack B.x B.stack (Real.logb 2 k)) :
      Local s k (some A) (some B)

theorem Local.decrease {a b : Option (State s)} (h : Local s k a b) :
    weight b + Real.logb 2 k + 1 ≤ weight a := by
  cases h with
  | beginHere A f p =>
    change A.budget + _ + _ ≤ cap _
    unfold cap
    linarith [initial_budget A f]
  | progress A _ t => exact (t.progress A.valid A.range.2).2.2.2

def Instruction.legal (p : X → Option (State s)) (x : X) : Instruction X Y → Prop
  | .stop _ => True
  | .fork m _ c => ∀ i, Local s m (p x) (p (c i))

def Legal (D : Script X Y) (p : X → Option (State s)) := ∀ x, (D x).legal p x

namespace Legal
variable {p : X → Option (State s)}

theorem sized (H : Legal D p) : Sized D (fun x => weight (p x)) := by
  refine ⟨fun _ => weight_nonneg _,fun x => ?_⟩
  have k := H x
  cases r : D x with
  | stop => exact True.intro
  | fork m a c =>
    rw [r,Instruction.legal] at k
    exact fun i => (k i).decrease

theorem nodes (H : Legal D p) (start : p x = none) (n : ℕ) :
    ((run D n x).nodes : ℝ) ≤ (2:ℝ)^(cap s) := by
  have e := H.sized.nodes n x
  simpa only [start,weight] using e

theorem correct (H : Legal D p) (start : p x = none) (d : Exact D rel good)
    (fuel : cap s < n) (z : Z) :
    good x z ↔ ∃ y ∈ collect (run D n x), rel y z :=
  H.sized.result d (by simpa only [start,weight] using fuel) z

end Legal

end QIso.Stack

