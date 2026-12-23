import Quasigroup.JointProfileTest

/-! Build the small-index subgroup in the faithful joint image
from the two marginal descriptions. Its list also gives a membership test. -/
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

abbrev Exhibited (m L : ℕ) :=
  letI := Q.xAction
  letI : DistribMulAction Q.Joint Q.flip.X := Q.yAction
  Exhibit.{v,v,v,v} p Q.Joint Q.X Q.flip.X m L

variable (F : Q.SideProfile m q k) (H : Q.flip.SideProfile m q k) (D : F.Match H)

def exhibit : Q.Exhibited m (q*q*(k*k)) :=
  letI := Q.xAction
  letI : DistribMulAction Q.Joint Q.flip.X := Q.yAction
  F.combine H Q.marginalPair Q.left_through Q.right_through D _ (Q.isProduct_iff s F H)

theorem exhibit_length :
    letI := Q.xAction
    letI : DistribMulAction Q.Joint Q.flip.X := Q.yAction
    (Q.exhibit s F H D).s.length ≤ F.gen.list.length + H.gen.list.length := by
  letI := Q.xAction
  letI : DistribMulAction Q.Joint Q.flip.X := Q.yAction
  exact F.combine_size H Q.marginalPair Q.left_through Q.right_through D _ (Q.isProduct_iff s F H)

def toPanel (E : Q.Exhibited m L) : Q.Panel m L := by
  letI := Q.xAction
  letI := Q.yAction
  letI : DistribMulAction Q.Joint Q.flip.X := Q.yAction
  refine ⟨E.H,E.index,fun g => Sims.member Q.pairBase (p^(Q.a+Q.b)) g E.s,?_,E.model⟩
  intro g
  rw [Sims.decides Q.pair_card.le Q.pairBase_ok,E.gen]

def combinedPanel : Q.Panel m (q*q*(k*k)) := Q.toPanel (Q.exhibit s F H D)

end QIso.Tensor.Problem
