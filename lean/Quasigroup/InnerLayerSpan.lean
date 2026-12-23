import Quasigroup.ChiefQuotient

/-! The three subgroups lemma isolates the part of a soluble kernel on which perfectness can force a prime. The rest is central after this part is factored out. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Separation.InnerLayer
open Subgroup Extension
universe u v w
variable {G : Type u} [Group G] {W : Type u} [Group W] {H R S : Subgroup G}
    {p a b : ℕ} {π : G →* W}
set_option maxHeartbeats 550000


theorem idempotent [H.Normal] [R.Normal] (pf : Perfect H) :
    ⁅H,⁅H,R⁆⁆ = ⁅H,R⁆ := by
  refine le_antisymm (commutator_le_right _ _) ?_
  have e : ⁅⁅H,R⁆,H⁆ ≤ ⁅H,⁅H,R⁆⁆ := (commutator_comm _ _).le
  have t := rotate (H := H) e (show ⁅⁅R,H⁆,H⁆ ≤ ⁅H,⁅H,R⁆⁆ by
    rw [commutator_comm R]; exact e)
  rwa [pf] at t

abbrev part (π : G →* W) := ⁅(⊤ : Subgroup G),π.ker⁆

theorem below (π : G →* W) : part π ≤ π.ker := commutator_le_right _ _

abbrev middle (π : G →* W) := G ⧸ part π
def centralMap (π : G →* W) : middle π →* W :=
  QuotientGroup.lift _ π (below π)

theorem central (π : G →* W) : Central (centralMap π).ker := by
  rw [Central,centralMap,QuotientGroup.ker_lift,
    ←Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective (part π)),←map_commutator]
  exact ((vanishes (part π) _).mp le_rfl).le

theorem span_lift [H.Normal] (e : H ≤ π.ker)
    (s : π.ker ≤ part π) : (QuotientGroup.lift H π e).ker ≤ part (QuotientGroup.lift H π e) := by
  rw [part,QuotientGroup.ker_lift,
    ←Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective H),←map_commutator]
  exact Subgroup.map_mono s

theorem spans (π : G →* W) (pf : Perfect (⊤ : Subgroup G)) :
    (QuotientGroup.mk' (part π)).ker ≤ part (QuotientGroup.mk' (part π)) := by
  unfold part
  rw [QuotientGroup.ker_mk']
  exact (idempotent pf).symm.le

end QIso.Separation.InnerLayer

