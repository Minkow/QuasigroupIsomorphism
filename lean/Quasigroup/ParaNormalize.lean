import Quasigroup.ParaTransfer

/-! Restricting the tensor isomorphism to the linear subgroup gives a
potential there, even if the characteristic divides the half-rank. -/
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

def duality : Change (MulEquiv.refl G) (V I K) (Covector p (V I K)) := by
  refine ⟨s.total one,fun g y => AddMonoidHom.ext fun x => ?_⟩
  change s.total one (g • y) x = s.total one y (g⁻¹ • x)
  rw [Shape.total_apply,Shape.total_apply,←B.isometry g (g⁻¹ • x) y,smul_inv_smul]

def tensorMap : Change (MulEquiv.refl G) (V I K ⊗[ZMod p] V I K) (A I K) :=
  viaForm (B.duality one)

variable [CharP K p] (large : 9 ≤ Fintype.card I)
include one large

theorem origin (P : Patch G (V I K)) :
    ∃ z : V I K, ∀ g, P.error (B.levi g) = B.levi g • z - z := by
  letI := DistribMulAction.compHom (V I K) B.levi
  exact normalize B.levi (AddEquiv.refl _) (fun _ _ => rfl) (B.levi_vector one large) P

theorem origin_end (P : Patch G (A I K)) :
    ∃ z : A I K, ∀ g, P.error (B.levi g) = B.levi g • z - z := by
  letI := DistribMulAction.compHom (V I K) B.levi
  refine normalize B.levi (B.tensorMap one).e ?_ (B.levi_square one large) P
  intro g v
  have e := (B.tensorMap one).law (B.levi g) v
  exact e

end Frame
end QIso.Parabolic
