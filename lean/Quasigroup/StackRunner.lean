import Quasigroup.Calls
import Mathlib.Data.List.FinRange

/-! A finite executable driver. A failed node is a genuine terminal leaf. Disjunctions are flattened before merging, so internal unions need not themselves be cosets. -/
set_option autoImplicit false
namespace QIso.Stack
open Finset
universe u v w
variable {X : Type u} {Y : Type v} {Z : Type w}

inductive Instruction (X : Type u) (Y : Type v)
  | stop (out : Option Y)
  | fork (k : ℕ) (pos : 0 < k) (next : Fin k → X)

abbrev Script (X : Type u) (Y : Type v) := X → Instruction X Y

def Instruction.expand (f : X → Search Y) : Instruction X Y → Search Y
  | .stop t => .leaf t.toList
  | .fork k _ c => .split k (fun i => f (c i))

def run (D : Script X Y) : ℕ → X → Search Y
  | 0,_ => .leaf []
  | n+1,x => (D x).expand (run D n)

def collect : Search Y → List Y
  | .leaf l => l
  | .split k t => (List.finRange k).flatMap fun i => collect (t i)

theorem collect_iff (T : Search Y) (y : Y) : y ∈ collect T ↔ T.accepts y := by
  induction T with
  | leaf => rfl
  | split _ t ih => simp [collect,Search.accepts,ih]

def hit (rel : Y → Z → Prop) (T : Search Y) (z : Z) := ∃ y, T.accepts y ∧ rel y z

theorem hit_iff (rel : Y → Z → Prop) (T : Search Y) (z : Z) :
    hit rel T z ↔ ∃ y ∈ collect T, rel y z := by simp only [collect_iff,hit]

def Instruction.means (rel : Y → Z → Prop) (good : X → Z → Prop) :
    Instruction X Y → Z → Prop
  | .stop a,z => ∃ y ∈ a.toList, rel y z
  | .fork _ _ c,z => ∃ i, good (c i) z

def Instruction.decreases (w : X → ℝ) (x : X) : Instruction X Y → Prop
  | .stop _ => True
  | .fork k _ c => ∀ i, w (c i) + Real.logb 2 k + 1 ≤ w x

structure Sized (D : Script X Y) (w : X → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ w x
  falls : ∀ x, (D x).decreases w x

def Exact (D : Script X Y) (rel : Y → Z → Prop) (good : X → Z → Prop) :=
  ∀ x z, good x z ↔ (D x).means rel good z

theorem log_pos {n : ℕ} (n' : 0 < n) : 0 ≤ Real.logb 2 n :=
  Real.logb_nonneg (by norm_num) (by exact_mod_cast n')

end QIso.Stack

