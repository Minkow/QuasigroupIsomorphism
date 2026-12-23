import Quasigroup.SignedActive

/-! The two ordinary slots in linear type are obtained by restricting
to the lifted determinant-one group. This argument needs no upper radical. -/
noncomputable section
set_option autoImplicit false
open scoped Classical TensorProduct
namespace QIso.Signed
open Parabolic Parabolic.Side Detection Tensor
universe u v w r l i j t m
variable {K : Type u} [Field K] {I : Type v} [DecidableEq I]
  {s : Shape K} {i j k a b c : I} {d e f : Side} {x y : K}
local notation "End" => AddMonoid.End

variable [Fintype I]

variable {G : Type w} [Group G] [DistribMulAction G (V I K)]

open Moving
variable {g r : G} {H D : Subgroup G}

variable {F : Component s I G} {C J B : Set I} {form : Bool}

variable {z v w : V I K}

open Matrix BlockTest
variable {L N : SpecialLinearGroup I K}

open Gluing Gluing.Patch Standard
attribute [local instance] naturalAction contra Tensor.diagonal
variable {p : ℕ} [Fact p.Prime] [Finite K] [Module (ZMod p) K]
    {ψ : K →+ ZMod p} (one : ψ 1 = 1)
namespace HasRoots
variable (h : HasRoots F form Set.univ)

def firstLeg :
    letI := DistribMulAction.compHom (V I K) h.embedSL
    Leg (SpecialLinearGroup I K) (V I K) (I → K) := by
  letI := DistribMulAction.compHom (V I K) h.embedSL
  exact ⟨read pos,place pos,fun g => (h.embedded g).first,
    fun g v => ((h.embedded g).left v).symm⟩

theorem second_action (L : SpecialLinearGroup I K) (v : V I K) :
    s.second one (h.embedSL L • v).2 = L • s.second one v.2 := by
  apply AddMonoidHom.ext
  intro x
  rw [contra_apply,Shape.second_apply,Shape.second_apply,
    (h.embedded L).second (F.iso _)]
  rfl

theorem second_return (L : SpecialLinearGroup I K) (f : Covector p (I → K)) :
    ((0 : I → K),(s.second one).symm (L • f)) =
      h.embedSL L • ((0 : I → K),(s.second one).symm f) := by
  apply Prod.ext
  · rw [(h.embedded L).first,mulVec_zero]
  apply (s.second one).injective
  rw [h.second_action one]
  simp only [AddEquiv.apply_symm_apply]

def secondLeg :
    letI := DistribMulAction.compHom (V I K) h.embedSL
    Leg (SpecialLinearGroup I K) (V I K) (Covector p (I → K)) := by
  letI := DistribMulAction.compHom (V I K) h.embedSL
  exact ⟨(s.second one).toAddMonoidHom.comp (read neg),
    (place neg).comp (s.second one).symm.toAddMonoidHom,
    h.second_action one,h.second_return one⟩

theorem sum_legs :
    letI := DistribMulAction.compHom (V I K) h.embedSL
    h.firstLeg.Covers (h.secondLeg one) := by
  letI := DistribMulAction.compHom (V I K) h.embedSL
  intro v
  change (v.1,0) + (0,(s.second one).symm (s.second one v.2)) = v
  simp

end HasRoots

end QIso.Signed
