import Quasigroup.JointRowsBack

/-! Remove the fixed subspaces in both slots. Restore them in
reverse order on subgroups determined by the actual cocycle. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Tensor.Problem
open Gluing Gluing.Patch Short Module
attribute [local instance] diagonal
universe u v w t i
variable {p : ℕ} [Fact p.Prime] {m n L h a b : ℕ} (Q : Problem.{u,v,w} p)

structure Trim where
  left : Q.FixedRows
  right : Q.flip.FixedRows

namespace Trim
variable {Q} (T : Q.Trim)

def other : T.left.active.flip.FixedRows := ⟨T.right.E,T.right.fix⟩

def core : Problem.{u,v,w} p := T.other.active.flip

theorem fits (f : Q.Fits m) : T.core.Fits m :=
  (T.other.fits (T.left.fits f).flip).flip

def target (v : Q.M) : T.core.M := T.other.target (T.left.target v)

def back (v : Q.M) (a : T.core.P.Solution (T.target v)) : Q.P.Solution v :=
  T.left.back v (T.other.back _ a)

theorem back_size (v : Q.M) (a : T.core.P.Solution (T.target v)) :
    (T.back v a).val.number ≤ Nat.log2 (Nat.card Q.G) :=
  T.left.back_size v _

theorem costs (f : Q.Fits m) :
    T.left.tail.steps + T.other.tail.steps ≤ 2*m ∧
    Nat.card Q.Y ≤ p^m ∧ Nat.card T.left.active.X ≤ p^m := by
  obtain ⟨a,b⟩ := T.left.costs f
  obtain ⟨c,d⟩ := T.other.costs (T.left.fits f).flip
  exact ⟨by omega,b,d⟩

end Trim

end QIso.Tensor.Problem
