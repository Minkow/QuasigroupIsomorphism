import Quasigroup.JointFreeTest

/-! Distinguish the product from the central graph by sifting the
first generators against one table on the two slots. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Tensor.Problem
open Gluing Gluing.Patch Short Module
attribute [local instance] diagonal
universe u v w t i
variable {p : ℕ} [Fact p.Prime] {m n L h a b : ℕ} (Q : Problem.{u,v,w} p)

open Twins
variable {q k d : ℕ} (s : Q.Input)

abbrev SideProfile (m q k : ℕ) :=
  Twins.Profile.{v,v,v} p Q.Marginal.subtype m q k

variable (F : Q.SideProfile m q k) (H : Q.flip.SideProfile m q k)

def isProduct : Bool :=
  letI := Q.xBoth
  letI := Q.yBoth
  let tab := Q.jointTable s
  F.gen.list.all fun c =>
    (Sims.sift Q.pairBase tab (c.val.val,(1:Q.flip.Marginal))).isNone

theorem isProduct_iff : Q.isProduct s F = true ↔ (F.pair H Q.marginalPair).Full := by
  rw [F.independent_iff H Q.marginalPair,isProduct,List.all_eq_true]
  exact forall_congr' fun c => forall_congr' fun _ => Q.isolated_iff s c.val.val

theorem table_size : (Q.jointTable s).length ≤ (Q.a+Q.b)*p^(Q.a+Q.b) := by
  letI := Q.xBoth
  letI := Q.yBoth
  exact (Sims.length Q.pairBase _ _).trans
    (Nat.mul_le_mul_right _ Q.pairBase_length.le)

end QIso.Tensor.Problem
