import Quasigroup.SignedPanelPairs

/-! A uniform panel in both signed models. The marker for a later slot centralizes the earlier localized radical on the nose. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.SignedPanel
open Parabolic Parabolic.Side Detection Moving Signed CentralOrbit
universe u v w
variable {K : Type u} [Field K] {I : Type v} [Fintype I] [DecidableEq I]
    {s : Shape K} {i j k l : I} {d e : Side} {G : Type w} [Group G] [DistribMulAction G (V I K)]
    {F : Component s I G} {form : Bool} {J : Set I}
    (h : HasRoots F form Set.univ) (E : Reserve Set.univ J i j)
set_option maxHeartbeats 640000

variable (A : Locations ↪ I)

def panel [Finite K] (p : ℕ) [Fact p.Prime] [Module (ZMod p) K] :
    Panel p (F.region form (remaining A)) Side (Nat.card (V I K)^2) where
  U t d := part F form (remaining A) (A (t,0)) (A (t,1)) d
  a t d := h.tag (reserve A t) d
  power t d := (F.power p d (A (t,0)) (A (t,1))).of_injective _
    (Subgroup.inclusion_injective inf_le_left)
  stable t := stable h (reserve A t)
  fixed t d _ m := F.commute (h.in_factor (reserve A t) d) (h.tag_eq (reserve A t) d)
    ((reserve A t).anchor _ m)
  normal t := normal (reserve A t)
  spans t := spans h (reserve A t)
  apart _ u e d _ _ m := F.commute (h.in_factor (reserve A u) d)
    (h.tag_eq (reserve A u) d) (fun _ _ => ⟨F.inactive (elsewhere A e.ne 0) m.2 _ _,
      F.inactive (elsewhere A e.ne 1) m.2 _ _⟩)
  cost t d := F.price d (reserve A t).separate inf_le_left

include h in
theorem perfect (big : 9 ≤ Fintype.card I) :
    Separation.Perfect (F.region form (remaining A)) := by
  have q := ((h.restrict (Set.subset_univ _)).perfect (room A big)).image
    (F.region form (remaining A)).subtype
  rwa [←MonoidHom.range_eq_map,Subgroup.range_subtype] at q

include h in
theorem index [Finite K] (big : 9 ≤ Fintype.card I) (top : F.region form Set.univ = ⊤) :
    (F.region form (remaining A)).index ≤ Nat.card (V I K)^14 := by
  obtain ⟨j,m⟩ := (Set.ncard_pos (Set.toFinite (remaining A))).mp
    (lt_trans (by decide : 0 < 2) (room A big))
  have b := h.region_index (Set.subset_univ _) m A (by intro i _ a; exact not_not.mp a)
  rw [top,Subgroup.relIndex_top_right,←pow_mul,show Nat.card Locations = 6 by
    rw [Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]] at b
  exact b

end QIso.SignedPanel

