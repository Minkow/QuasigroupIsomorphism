import Quasigroup.PerfectLifts

/-! Only existence of lifts through finite central extensions is
needed. Uniqueness and the commutator generation of every kernel follow. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Separation
open Subgroup
universe u v w
variable {G : Type u} [Group G] {H K L T : Subgroup G}

namespace Extension
variable {W : Type u} [Group W] {D : Type u} [Group D]
    {π : G →* W} {η : W →* D} {x y : G}

def Closed (W : Type u) [Group W] : Prop :=
  ∀ {P : Type u} [Group P] [Finite P] (f : P →* W), Function.Surjective f →
    Perfect (⊤ : Subgroup P) → Central f.ker → f.ker = ⊥

structure Universal (η : W →* D) : Prop where
  full : Function.Surjective η
  perfect : Perfect (⊤ : Subgroup W)
  central : Central η.ker
  lift : ∀ {P : Type u} [Group P] [Finite P] (f : P →* D), Function.Surjective f →
    Central f.ker → ∃ s : W →* P, ∀ x, f (s x) = η x

theorem Universal.closed (h : Universal η) : Closed W := by
  intro P _ _ f sur perfect k
  obtain ⟨s,e⟩ := h.lift (η.comp f) (h.full.comp sur) (composite perfect k h.central)
  have one := unique η h.central h.perfect (f.comp s) (MonoidHom.id W) e
  have a : ∀ x, f (s x) = x := fun x => DFunLike.congr_fun one x
  have two := unique f k perfect (s.comp f) (MonoidHom.id P) (fun x => a (f x))
  apply (MonoidHom.ker_eq_bot_iff f).mpr
  exact Function.LeftInverse.injective
    (show Function.LeftInverse s f from fun x => DFunLike.congr_fun two x)

theorem perfect_quotient (pf : Perfect (⊤ : Subgroup G)) (H : Subgroup G) [H.Normal] :
    Perfect (⊤ : Subgroup (G ⧸ H)) := by
  have h := pf.image (QuotientGroup.mk' H)
  rwa [Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective H)] at h

theorem lifted_full (h : Function.Surjective π) [H.Normal] (le : H ≤ π.ker) :
    Function.Surjective (QuotientGroup.lift H π le) := by
  intro w
  obtain ⟨x,rfl⟩ := h w
  exact ⟨↑x,rfl⟩

theorem Closed.spans [Finite G] (h : Closed W) (pf : Perfect (⊤ : Subgroup G))
    (f : G →* W) (sur : Function.Surjective f) : f.ker ≤ ⁅(⊤ : Subgroup G),f.ker⁆ := by
  let H := ⁅(⊤ : Subgroup G),f.ker⁆
  have le : H ≤ f.ker := commutator_le_right _ _
  have e : Central (QuotientGroup.lift H f le).ker := by
    rw [Central,QuotientGroup.ker_lift,
      ←Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective H),←map_commutator]
    exact ((vanishes H H).mp le_rfl).le
  have r := h _ (lifted_full sur le) (perfect_quotient pf H) e
  rw [QuotientGroup.ker_lift] at r
  exact (vanishes H f.ker).mpr r

end Extension
end QIso.Separation
