import Quasigroup.DetectorRank
import Quasigroup.MatrixFlag

/-! Identify the iterated Hom with a two-factor tensor. Both dimensions are bounded before passing to the actual subquotient. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Detector
open Gluing Tensor AxisSteps
universe u v w t i j
variable {H : Type u} [Group H]
    {V : Type v} [AddCommGroup V] [DistribMulAction H V]
    {X : Type w} [AddCommGroup X] [DistribMulAction H X]
    {W : Type t} [AddCommGroup W] [DistribMulAction H W]
    {R : Section H V X} {D E : AddSubgroup V} {B : AddSubgroup W}
set_option maxHeartbeats 720000

variable {A : Type i} [AddCommGroup A] [DistribMulAction H A] {p : ℕ} [Fact p.Prime]

attribute [local instance high] both mapsSMul
variable {M : AddSubgroup (A →+ V)} {L : Section H (A →+ V) X}

variable {I : Type j} {N : I → Space.{u,i} p H} {n : ℕ}

open scoped TensorProduct
open Module BlockTest
attribute [local instance] contra diagonal
variable {m : ℕ}
set_option maxHeartbeats 1040000

def contract (a b : Space.{u,i} p H) :
    Section H (Covector p a.U ⊗[ZMod p] b.U) (arrow a b).U where
  rel x y := FlagLift.contract p a.U b.U x = y
  zero := map_zero _
  sub := by
    rintro x _ y _ rfl rfl
    exact map_sub _ x y
  equiv := by
    rintro h x _ rfl
    apply DFunLike.ext
    intro v
    change FlagLift.contract p a.U b.U (h • x) v = h • FlagLift.contract p a.U b.U x (h⁻¹ • v)
    simpa only [smul_inv_smul] using FlagLift.diagonal_eval h x (h⁻¹ • v)
  unique := fun h k => h.symm.trans k
  onto := (FlagLift.contract p a.U b.U).surjective

variable {Y : Type i} [AddCommGroup Y] [DistribMulAction H Y]

def pair (a b : Space.{u,i} p H) (ha : finrank (ZMod p) a.U ≤ m) (hb : finrank (ZMod p) b.U ≤ m)
    (R : Section H (arrow a b).U Y) : Mixed.Word p m H Y := by
  letI : Finite (Covector p a.U) := finite_homs _ _
  letI : FiniteDimensional (ZMod p) (Covector p a.U) := Module.Finite.of_finite
  letI : FiniteDimensional (ZMod p) b.U := Module.Finite.of_finite
  exact .pair (Covector p a.U) b.U ((rank_dual a).le.trans ha) hb ((contract a b).trans R)

end QIso.Detector

