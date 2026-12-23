import Quasigroup.ParaLevi

/-! Ordinary cohomology on the displayed Levi factor follows from four
special linear tensor statements over the prime field. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Parabolic
open Matrix
universe u v w r
variable {K : Type u} [Field K] {I : Type v} [DecidableEq I]
    {i j k l a b : I} {x y t : K}

open Side
variable {s : Shape K} {d e : Side}

variable [Fintype I]

variable {G : Type w} [Group G] [DistribMulAction G (V I K)]

namespace Frame
variable (B : Frame (I := I) s G)

open Gluing Gluing.Patch
attribute [local instance] BlockTest.adjoint
attribute [local instance 2000] BlockTest.adjointSmul

open BlockTest Standard Tensor
open scoped TensorProduct
attribute [local instance] naturalAction contra Tensor.diagonal
variable {p : ℕ} [Fact p.Prime] [Finite K] [Module (ZMod p) K]
    {ψ : K →+ ZMod p} (one : ψ 1 = 1)

variable [CharP K p] (large : 9 ≤ Fintype.card I)
include one large

theorem levi_vector :
    letI := DistribMulAction.compHom (V I K) B.levi
    HOneZero (SpecialLinearGroup I K) (V I K) := by
  letI := DistribMulAction.compHom (V I K) B.levi
  letI : Finite (Covector p (I → K)) :=
    Finite.of_injective _ (s.second (I := I) one).symm.injective
  apply Leg.combine _ _ (B.cover one)
  · exact sl_natural p K large (Section.same _ _)
  exact sl_dual p K large (Section.same _ _)

theorem levi_square :
    letI := DistribMulAction.compHom (V I K) B.levi
    HOneZero (SpecialLinearGroup I K) (V I K ⊗[ZMod p] V I K) := by
  letI := DistribMulAction.compHom (V I K) B.levi
  letI : Finite (Covector p (I → K)) :=
    Finite.of_injective _ (s.second (I := I) one).symm.injective
  letI : FiniteDimensional (ZMod p) (I → K) := Module.Finite.of_finite
  letI : FiniteDimensional (ZMod p) (Covector p (I → K)) := Module.Finite.of_finite
  letI : Finite ((I → K) ⊗[ZMod p] (I → K)) := Module.finite_of_finite (ZMod p)
  letI : Finite (Covector p (I → K) ⊗[ZMod p] Covector p (I → K)) :=
    Module.finite_of_finite (ZMod p)
  apply Leg.square _ _ (B.cover one)
  · exact sl_natural_tensor p K large (Section.same _ _)
  · exact sl_mixed p K large
  · exact sl_reverse p K large
  exact sl_dual_tensor p K large (Section.same _ _)

end Frame
end QIso.Parabolic
