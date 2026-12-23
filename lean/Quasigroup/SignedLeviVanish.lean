import Quasigroup.SignedLeviLegs

/-! Ordinary degree-one and degree-two cohomology on the lifted
Levi subgroup. Each of the four ordinary tensor cases uses the same two legs. -/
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

open Ordinary
variable [CharP K p] (large : 9 ≤ Fintype.card I)
include one large

theorem levi_active :
    letI := DistribMulAction.compHom (V I K) h.embedSL
    Active (SpecialLinearGroup I K) (V I K) := by
  letI := DistribMulAction.compHom (V I K) h.embedSL
  have a := Ordinary.vector p K large
  have b := Ordinary.functional (p := p) K large
  have t := h.sum_legs one
  refine ⟨Leg.combine _ _ t a.h1 b.h1,?_⟩
  intro z fixed
  have f := a.h0 (h.firstLeg.out z) (fun g => by rw [←h.firstLeg.go,fixed])
  have k := b.h0 ((h.secondLeg one).out z) (fun g => by rw [←(h.secondLeg one).go,fixed])
  rw [←t z,f,k,map_zero,map_zero,zero_add]

theorem levi_vanish :
    letI := DistribMulAction.compHom (V I K) h.embedSL
    HOneZero (SpecialLinearGroup I K) (V I K ⊗[ZMod p] V I K) := by
  letI := DistribMulAction.compHom (V I K) h.embedSL
  let σ := MulEquiv.refl (SpecialLinearGroup I K)
  have a : Slot p σ (I → K) := .inl ⟨⟨AddEquiv.refl _,fun _ _ => rfl⟩⟩
  have b : Slot p σ (Covector p (I → K)) := .inr ⟨⟨AddEquiv.refl _,fun _ _ => rfl⟩⟩
  exact Leg.square _ _ (h.sum_legs one) (Slot.tensor large a a)
    (Slot.tensor large b a) (Slot.tensor large a b) (Slot.tensor large b b)

end HasRoots

end QIso.Signed
