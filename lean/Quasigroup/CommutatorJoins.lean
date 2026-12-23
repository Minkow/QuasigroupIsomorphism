import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! Bounds on commutators modulo a normal subgroup, from the
three subgroups lemma and the centralizer test. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Separation
open Subgroup
universe u v w
variable {G : Type u} [Group G] {H K L T : Subgroup G}

theorem vanishes (T L : Subgroup G) [T.Normal] :
    L ≤ T ↔ L.map (QuotientGroup.mk' T) = ⊥ := by
  rw [Subgroup.map_eq_bot_iff,QuotientGroup.ker_mk']

theorem rotate [T.Normal] (a : ⁅⁅K,L⁆,H⁆ ≤ T) (b : ⁅⁅L,H⁆,K⁆ ≤ T) :
    ⁅⁅H,K⁆,L⁆ ≤ T := by
  rw [vanishes,map_commutator,map_commutator] at a b ⊢
  exact commutator_commutator_eq_bot_of_rotate a b

theorem join_iff [T.Normal] :
    ⁅H ⊔ K,L⁆ ≤ T ↔ ⁅H,L⁆ ≤ T ∧ ⁅K,L⁆ ≤ T := by
  simp only [vanishes T,map_commutator,Subgroup.map_sup,
    commutator_eq_bot_iff_le_centralizer,sup_le_iff]

theorem join_left (H K L : Subgroup G) [H.Normal] [K.Normal] [L.Normal] :
    ⁅H ⊔ K,L⁆ = ⁅H,L⁆ ⊔ ⁅K,L⁆ := by
  refine le_antisymm (join_iff.mpr ⟨le_sup_left,le_sup_right⟩) ?_
  exact sup_le (commutator_mono le_sup_left le_rfl) (commutator_mono le_sup_right le_rfl)

theorem join_right (L H K : Subgroup G) [H.Normal] [K.Normal] [L.Normal] :
    ⁅L,H ⊔ K⁆ = ⁅L,H⁆ ⊔ ⁅L,K⁆ := by
  rw [commutator_comm L,join_left,commutator_comm H,commutator_comm K]

end QIso.Separation
