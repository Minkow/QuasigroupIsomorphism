import Quasigroup.ParaCenter

/-! Two equivariant projections from the split space restricted to
the Levi group. The second projection uses the additive dual of the first. -/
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

def naturalLeg :
    letI := DistribMulAction.compHom (V I K) B.levi
    Leg (SpecialLinearGroup I K) (V I K) (I → K) := by
  letI := DistribMulAction.compHom (V I K) B.levi
  exact ⟨read .pos,place .pos,B.first,fun g v => (B.position g v).symm⟩

theorem second_leg (g : SpecialLinearGroup I K) (v : V I K) :
    s.second one (B.levi g • v).2 = g • s.second one v.2 := by
  apply AddMonoidHom.ext
  intro x
  rw [contra_apply,Shape.second_apply,Shape.second_apply,B.half]
  rfl

theorem returns (g : SpecialLinearGroup I K) (f : Covector p (I → K)) :
    ((0 : I → K),(s.second one).symm (g • f)) =
      B.levi g • ((0 : I → K),(s.second one).symm f) := by
  apply Prod.ext
  · rw [B.first,mulVec_zero]
  apply (s.second one).injective
  rw [B.second_leg one]
  simp only [AddEquiv.apply_symm_apply]

def dualLeg :
    letI := DistribMulAction.compHom (V I K) B.levi
    Leg (SpecialLinearGroup I K) (V I K) (Covector p (I → K)) := by
  letI := DistribMulAction.compHom (V I K) B.levi
  exact ⟨(s.second one).toAddMonoidHom.comp (read .neg),
    (place .neg).comp (s.second one).symm.toAddMonoidHom,
    B.second_leg one,B.returns one⟩

theorem cover :
    letI := DistribMulAction.compHom (V I K) B.levi
    B.naturalLeg.Covers (B.dualLeg one) := by
  letI := DistribMulAction.compHom (V I K) B.levi
  intro v
  change (v.1,0) + (0,(s.second one).symm (s.second one v.2)) = v
  simp

end Frame
end QIso.Parabolic
