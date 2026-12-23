import Quasigroup.TensorProjection

/-! Pass from an arbitrary acting group to its faithful simultaneous
image. Both the tensor subquotient and the cocycle are transported
through the same projection and translation quotient. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Tensor
open Gluing Module Short
attribute [local instance] diagonal
universe u v w
variable {p : ℕ} [Fact p.Prime]

namespace Problem
variable (Q : Problem.{u,v,w} p)

def xAction : DistribMulAction Q.Joint Q.X :=
  DistribMulAction.compHom _ ((MonoidHom.fst _ _).comp Q.Joint.subtype)
def yAction : DistribMulAction Q.Joint Q.Y :=
  DistribMulAction.compHom _ ((MonoidHom.snd _ _).comp Q.Joint.subtype)

theorem pull (g : Q.G) (z : Q.X ⊗[ZMod p] Q.Y) : letI := Q.xAction
    letI := Q.yAction
    Q.projection g • z = g • z := by
  letI := Q.xAction
  letI := Q.yAction
  induction z using TensorProduct.induction_on with
  | zero => rw [smul_zero,smul_zero]
  | tmul x y => rw [pure,pure]; rfl
  | add x y hx hy => rw [smul_add,smul_add,hx,hy]

def projectedRelation : letI := Q.xAction
    letI := Q.yAction
    letI := Q.descent.act
    Section Q.Joint (Q.X ⊗[ZMod p] Q.Y) (Q.M ⧸ Q.translations) := by
  letI := Q.xAction
  letI := Q.yAction
  letI := Q.descent.act
  refine ⟨fun z w => ∃ v, Q.R.rel z v ∧ Q.target v = w,
    ⟨_,Q.R.zero,map_zero _⟩,?_,?_,?_,?_⟩
  · rintro _ _ _ _ ⟨_,h,rfl⟩ ⟨_,k,rfl⟩
    exact ⟨_,Q.R.sub h k,map_sub _ _ _⟩
  · rintro a z _ ⟨v,h,rfl⟩
    obtain ⟨g,rfl⟩ := Q.onto a
    rw [Q.pull]
    exact ⟨_,Q.R.equiv g h,(Q.descent.project g v).symm⟩
  · rintro _ _ _ ⟨_,h,rfl⟩ ⟨_,k,rfl⟩
    exact congrArg Q.target (Q.R.unique h k)
  intro w
  obtain ⟨v,rfl⟩ := QuotientAddGroup.mk'_surjective Q.translations w
  obtain ⟨z,h⟩ := Q.R.onto v
  exact ⟨z,v,h,rfl⟩

def projected : Problem.{v,v,w} p where
  G := Q.Joint
  X := Q.X
  Y := Q.Y
  M := Q.M ⧸ Q.translations
  onX := Q.xAction
  onY := Q.yAction
  onM := Q.descent.act
  R := Q.projectedRelation
  P := Q.descent.descend

def projectedInput (s : Q.Input) : Q.projected.Input := ⟨_,Q.projection_list s⟩

theorem faithful : Function.Injective Q.projected.both := by
  intro x y e
  apply Subtype.ext
  exact e

theorem projected_error (g : Q.G) :
    Q.projected.P.error (Q.projection g) = Q.target (Q.P.error g) :=
  Q.descent.down g

end Problem
end QIso.Tensor
