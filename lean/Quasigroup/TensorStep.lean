import Quasigroup.TensorAction

/-! A proper submodule of one slot gives two consecutive calls
on tensor subquotients. No splitting of the representation is used. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Tensor
open Gluing Module
universe u v w t r s
variable {G : Type u} [Group G] {p : ℕ}
  {X : Type v} [AddCommGroup X] [Module (ZMod p) X] [DistribMulAction G X]
  {Y : Type w} [AddCommGroup Y] [Module (ZMod p) Y] [DistribMulAction G Y]
  {Z : Type t} [AddCommGroup Z] [Module (ZMod p) Z] [DistribMulAction G Z]
  {W : Type r} [AddCommGroup W] [Module (ZMod p) W] [DistribMulAction G W]

attribute [local instance] diagonal

variable (U : Submodule (ZMod p) X) (h : InvariantUnder G U.toAddSubgroup)

def below : DistribMulAction G U := Section.subAction h

def above : DistribMulAction G (X ⧸ U) :=
  ((Section.neutral G X).bySpace h).act

theorem lower_eq (g : G) (z : U) : letI := below U h
    U.subtype (g • z) = g • U.subtype z := rfl

theorem upper_eq (g : G) (x : X) : letI := above U h
    U.mkQ (g • x) = g • U.mkQ x :=
  (((Section.neutral G X).bySpace h).project g x).symm

variable (Y)

def slot :
    letI := below U h
    letI := above U h
    Pair G (↥U ⊗[ZMod p] Y) (X ⊗[ZMod p] Y) ((X ⧸ U) ⊗[ZMod p] Y) := by
  letI := below U h
  letI := above U h
  refine ⟨(U.subtype.rTensor Y).toAddMonoidHom,(U.mkQ.rTensor Y).toAddMonoidHom,
    intertwines U.subtype (lower_eq U h),intertwines U.mkQ (upper_eq U h),
    LinearMap.rTensor_surjective Y U.mkQ_surjective,?_⟩
  intro x
  change U.mkQ.rTensor Y x = 0 ↔ ∃ z, U.subtype.rTensor Y z = x
  rw [← LinearMap.mem_ker,rTensor_mkQ,LinearMap.mem_range]

variable {Y} {M : Type s} [AddCommGroup M] [DistribMulAction G M]
  (R : Section G (X ⊗[ZMod p] Y) M)

def inducedStep :=
  letI := below U h
  letI := above U h
  (slot Y U h).step R

theorem induced_stable : InvariantUnder G (inducedStep U h R) :=
  letI := below U h
  letI := above U h
  (slot Y U h).stable R

def firstFactor (P : Patch G M) :
    letI := above U h
    letI := (P.bySpace (induced_stable U h R)).act
    Section G ((X ⧸ U) ⊗[ZMod p] Y) (M ⧸ inducedStep U h R) :=
  letI := below U h
  letI := above U h
  (slot Y U h).upper R P

def secondFactor (P : Patch G M) :
    letI := below U h
    letI := P.subaction (induced_stable U h R)
    Section (P.through (induced_stable U h R)) (↥U ⊗[ZMod p] Y) (inducedStep U h R) :=
  letI := below U h
  letI := above U h
  (slot Y U h).lowerCall R P

end QIso.Tensor
