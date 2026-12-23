import Quasigroup.JointSubproblem
import Quasigroup.SignedDisplay

/-! Transfer the quotient coordinates to the actual tensor section.
The active solver is called once, before either fixed part is restored. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Tensor.Problem
open Gluing Gluing.Patch Short Module
attribute [local instance] diagonal
universe u v w t i
variable {p : ℕ} [Fact p.Prime] {m n L h a b : ℕ} (Q : Problem.{u,v,w} p)

abbrev Display (m : ℕ) := Signed.Display.{u,v,v,v} p Q.G Q.X Q.Y m

variable (C : Q.Display m)

def trim : Q.Trim :=
  ⟨⟨C.left.E,C.left.fix⟩,⟨C.right.E,C.right.fix⟩⟩

def chart : (Q.trim C).core.Chart m := C.model

def displaySolve (s : Q.Input) (v : Q.M) : Q.P.Solution v :=
  let T := Q.trim C
  T.back v (T.core.applyChart (Q.chart C) s (T.target v))

theorem display_count (s : Q.Input) (v : Q.M) :
    (Q.displaySolve C s v).val.number ≤ Nat.log2 (Nat.card Q.G) :=
  (Q.trim C).back_size v _

theorem display_costs (f : Q.Fits m) :
    let T := Q.trim C
    T.core.Fits m ∧ T.left.tail.steps + T.other.tail.steps ≤ 2*m ∧
    Nat.card Q.Y ≤ p^m ∧ Nat.card T.left.active.X ≤ p^m :=
  ⟨(Q.trim C).fits f,(Q.trim C).costs f⟩

end QIso.Tensor.Problem
