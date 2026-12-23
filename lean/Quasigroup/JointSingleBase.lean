import Quasigroup.JointAnchor
import Quasigroup.BaseOrder
import Quasigroup.DerivedRun
import Quasigroup.InsideList

/-! Sift in the marginal linear group on a vector-space basis. All membership tests use the given matrices only. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Tensor.Problem
open Gluing Gluing.Patch Short Module
attribute [local instance] diagonal
universe u v w t i
variable {p : ℕ} [Fact p.Prime] {m n L : ℕ} (Q : Problem.{u,v,w} p)

open Subgroup CyclicScan Moving
variable {k c : ℕ}

open Separation

def slotTrack : Track.{v,v} p Q.a Q.Marginal where
  Ω := Q.X
  act := (DistribMulAction.compHom Q.X Q.Marginal.subtype).toMulAction
  U := linearBase p Q.X
  ok := by
    letI : DistribMulAction Q.Marginal Q.X :=
      DistribMulAction.compHom Q.X Q.Marginal.subtype
    intro g _ h
    exact Subtype.ext (AddEquiv.ext (linear_fixes g h))
  points := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p),Nat.card_eq_fintype_card,ZMod.card]
  length := by
    rw [linearBase,List.length_map,List.length_finRange]
    exact Track.room _ _

theorem slot_short : Q.slotTrack.U.length ≤ Q.a := by
  change (linearBase p Q.X).length ≤ Q.a
  rw [linearBase,List.length_map,List.length_finRange]

def slotTest : Q.Marginal → List Q.Marginal → Bool :=
  Sims.member Q.slotTrack.U (p^Q.a)

theorem slotTest_iff (g : Q.Marginal) (T : List Q.Marginal) :
    Q.slotTest g T = true ↔ g ∈ groupOf T :=
  Sims.decides Q.slotTrack.points Q.slotTrack.ok g T

abbrev rounds := Nat.log2 (p^(Q.a*Q.a))

theorem slotSize : Nat.card Q.Marginal < 2^(Q.rounds+1) :=
  (Q.slotTrack.order Q.slot_short).trans_lt Nat.lt_log2_self

variable (s : Q.Input)

abbrev singleList := s.val.map Q.singleMap

theorem singleList_full : groupOf (Q.singleList s) = ⊤ := by
  rw [singleList,Sims.project,s.property]
  exact Subgroup.map_top_of_surjective _ (SmallSlot.action Q.G Q.X).rangeRestrict_surjective

def stableList := NormalList.down Q.slotTest (Q.singleList s) Q.rounds Q.rounds

theorem stableList_eq : groupOf (Q.stableList s) = derived (⊤ : Subgroup Q.Marginal) Q.rounds :=
  (NormalList.computes Q.slotTest_iff Q.slotSize (Q.singleList_full s) _).1

theorem stableList_size : (Q.stableList s).length ≤ Q.rounds :=
  NormalList.short_each Q.slotTest_iff Q.slotSize (Q.singleList_full s) _

end QIso.Tensor.Problem
