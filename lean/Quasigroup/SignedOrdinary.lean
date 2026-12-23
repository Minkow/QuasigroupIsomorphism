import Quasigroup.SignedLeviVanish

/-! The three cohomological inputs for a large signed factor follow
from its root presentation and the explicit rank bound. -/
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

open Gluing Gluing.Patch Ordinary Separation
attribute [local instance] Tensor.diagonal
variable {p : ℕ} [Fact p.Prime] [Finite K] [Module (ZMod p) K] [CharP K p]
    [Finite G]

structure Vanishing (p : ℕ) (G W : Type*) [Group G] [AddCommGroup W] [Module (ZMod p) W]
    [DistribMulAction G W] : Prop where
  perfect : Perfect (⊤ : Subgroup G)
  active : Ordinary.Active G W
  square : HOneZero G (W ⊗[ZMod p] W)

omit [Finite G] in
theorem HasRoots.linear_vanish (h : HasRoots F false Set.univ)
    (top : F.region false Set.univ = ⊤) (large : 9 ≤ Fintype.card I) :
    Vanishing p G (V I K) := by
  obtain ⟨ψ,one⟩ := SmallIndex.coordinate p K
  letI := DistribMulAction.compHom (V I K) h.embedSL
  let T : Change (h.slEquiv top) (V I K) (V I K) := ⟨AddEquiv.refl _,fun _ _ => rfl⟩
  exact ⟨h.perfect_top (by rw [Set.ncard_univ,Nat.card_eq_fintype_card]; omega) top,
    (h.levi_active one large).transfer T,(T.tensor p T).pull (h.levi_vanish one large)⟩

theorem HasRoots.split_vanish (h : HasRoots F true Set.univ)
    (top : F.region true Set.univ = ⊤) (large : 9 ≤ Fintype.card I) :
    Vanishing p G (V I K) := by
  let B := h.frame (by omega) top
  have q := Component.refinement top
  have t := h.perfect_top (by rw [Set.ncard_univ,Nat.card_eq_fintype_card]; omega) top
  exact ⟨t,⟨B.natural (p := p) q (fun _ _ => t) large,
    B.fixed_zero large (SmallIndex.coordinate p K)⟩,B.ordinary q (fun _ _ => t) large⟩

theorem HasRoots.vanish (h : HasRoots F form Set.univ)
    (top : F.region form Set.univ = ⊤) (large : 9 ≤ Fintype.card I) :
    Vanishing p G (V I K) := by
  cases form
  · exact h.linear_vanish top large
  exact h.split_vanish top large

theorem HasRoots.on_active (h : HasRoots F form C) (large : 9 ≤ Fintype.card C) :
    letI := F.reduced form C
    Vanishing p (F.region form C) (V C K) :=
  letI := F.reduced form C
  h.active.vanish (F.active_total _ _) large

end QIso.Signed
