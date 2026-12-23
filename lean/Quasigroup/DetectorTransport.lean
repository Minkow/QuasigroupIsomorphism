import Quasigroup.DetectorSolver

/-! A short tensor word may be pulled back through a homomorphism with a kernel. This uses the diagonal action on the genuine tensor product. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Detector
open Gluing Tensor AxisSteps
universe u v w t i j
variable {H : Type u} [Group H]
    {V : Type v} [AddCommGroup V] [DistribMulAction H V]
    {X : Type v} [AddCommGroup X] [DistribMulAction H X]
    {W : Type t} [AddCommGroup W] [DistribMulAction H W]
    {R : Section H V X} {D E : AddSubgroup V} {B : AddSubgroup W}
set_option maxHeartbeats 720000

variable {A : Type i} [AddCommGroup A] [DistribMulAction H A] {p : ℕ} [Fact p.Prime]

attribute [local instance high] both mapsSMul
variable {M : AddSubgroup (A →+ V)} {L : Section H (A →+ V) X}

variable {I : Type j} {N : I → Space.{u,v} p H} {n : ℕ}

open scoped TensorProduct
open Module BlockTest
attribute [local instance] contra diagonal
variable {m : ℕ}
set_option maxHeartbeats 1040000

variable [Finite V] (sz : Fits N m) (two : Bound N 2 (⊤ : AddSubgroup V))
    (C : Chain H (⊤ : AddSubgroup V)) 

variable {K : Type w} [Group K] (π : K →* H)
set_option synthInstance.maxHeartbeats 143000
set_option synthInstance.maxSize 9000

def pull (l : Mixed.Word p m H X) :
    letI := DistribMulAction.compHom X π
    Mixed.Word p m K X := by
  letI := DistribMulAction.compHom X π
  cases l with
  | short size => exact .short size
  | pair A B a b R =>
    letI := DistribMulAction.compHom A π
    letI := DistribMulAction.compHom B π
    refine .pair A B a b ?_
    exact ⟨R.rel,R.zero,R.sub,fun g => R.equiv (π g),R.unique,R.onto⟩

def back (D : AddSubgroup V) (i : InvariantUnder H D) :
    letI := DistribMulAction.compHom V π
    InvariantUnder K D := fun g => i (π g)

omit [Finite V] in
theorem layer_pull (i : InvariantUnder H D) (j : InvariantUnder H E) :
    letI := DistribMulAction.compHom V π
    letI := Section.layerAct i j
    Section.layerAct (back π D i) (back π E j) =
      DistribMulAction.compHom (Section.Layer D E) π := by
  letI := DistribMulAction.compHom V π
  letI := Section.layerAct i j
  apply DistribMulAction.ext
  funext g x
  obtain ⟨y,rfl⟩ := (QuotientAddGroup.mk'_surjective (D.comap E.subtype)) x
  exact (Calls.project_act (back π D i) (back π E j) g y).trans
    (Calls.project_act i j (π g) y).symm

end QIso.Detector

