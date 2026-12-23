import Quasigroup.JointExhibit

/-! The two-slot interface asks for the one isomorphism actually produced by the subdirect product. In the product case no transport is called. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Tensor.Problem
open Gluing Gluing.Patch Short Module
attribute [local instance] diagonal
universe u v w t i
variable {p : ℕ} [Fact p.Prime] {m n L h a b : ℕ} (Q : Problem.{u,v,w} p)

open Twins
variable {q k : ℕ} (s : Q.Input)
  (F : Q.SideProfile m q k) (H : Q.flip.SideProfile m q k)

abbrev Link :=
  (bad : ¬ (F.pair H Q.marginalPair).Full) →
    F.Transport H ((F.pair H Q.marginalPair).graph F.quasi H.quasi bad)

variable (D : Q.Link F H)

def encounter : Q.Exhibited m (q*q*(k*k)) :=
  letI := Q.xAction
  letI : DistribMulAction Q.Joint Q.flip.X := Q.yAction
  if yes : Q.isProduct s F = true then
    F.independent H Q.marginalPair Q.left_through Q.right_through ((Q.isProduct_iff s F H).mp yes)
  else
    let bad := mt (Q.isProduct_iff s F H).mpr yes
    F.aligned H Q.marginalPair Q.left_through Q.right_through bad (D bad)

theorem encounter_length :
    letI := Q.xAction
    letI : DistribMulAction Q.Joint Q.flip.X := Q.yAction
    (Q.encounter s F H D).s.length ≤ F.gen.list.length + H.gen.list.length := by
  letI := Q.xAction
  letI : DistribMulAction Q.Joint Q.flip.X := Q.yAction
  unfold encounter
  dsimp only
  split
  · rw [Profile.independent_size]
  · rw [Profile.aligned_size]
    exact Nat.le_add_right _ _

def matchLink (T : F.Match H) : Q.Link F H := fun _ => T _

end QIso.Tensor.Problem
