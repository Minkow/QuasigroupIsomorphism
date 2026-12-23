import Quasigroup.JointAssembled
import Quasigroup.TwinFree
import Quasigroup.TwinChoice

/-! The subdirect pair on the actual two marginal images. The
maps to additive automorphisms here are the original representations. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Tensor.Problem
open Gluing Gluing.Patch Short Module
attribute [local instance] diagonal
universe u v w t i
variable {p : ℕ} [Fact p.Prime] {m n L h a b : ℕ} (Q : Problem.{u,v,w} p)

open Twins
abbrev Marginal := (SmallSlot.action Q.G Q.X).range

instance finiteMarginal : Finite Q.Marginal :=
  Finite.of_surjective _ (SmallSlot.action Q.G Q.X).rangeRestrict_surjective

def left : Q.Joint →* Q.Marginal :=
  ((MonoidHom.fst _ _).comp Q.Joint.subtype).codRestrict _ (by
    rintro ⟨_,g,rfl⟩
    exact ⟨g,rfl⟩)

def right : Q.Joint →* Q.flip.Marginal :=
  ((MonoidHom.snd _ _).comp Q.Joint.subtype).codRestrict _ (by
    rintro ⟨_,g,rfl⟩
    exact ⟨g,rfl⟩)

def marginalPair : Twins.Pair Q.Joint Q.Marginal Q.flip.Marginal where
  x := Q.left
  y := Q.right
  left := by
    rintro ⟨_,g,rfl⟩
    exact ⟨Q.projection g,rfl⟩
  right := by
    rintro ⟨_,g,rfl⟩
    exact ⟨Q.projection g,rfl⟩
  faithful := fun _ h k => Subtype.ext (Prod.ext (congrArg Subtype.val h) (congrArg Subtype.val k))

theorem left_through : letI := Q.xAction
    Through Q.marginalPair.x Q.Marginal.subtype :=
  letI := Q.xAction
  fun _ _ => rfl

theorem right_through : letI : DistribMulAction Q.Joint Q.flip.X := Q.yAction
    Through Q.marginalPair.y Q.flip.Marginal.subtype :=
  letI : DistribMulAction Q.Joint Q.flip.X := Q.yAction
  fun _ _ => rfl

end QIso.Tensor.Problem
