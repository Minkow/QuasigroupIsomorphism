import Quasigroup.IsolationProduct
import Quasigroup.IsolationFrattini

/-! Choose the lift before the list of other characteristics is known. It acts trivially on every small module of coprime exponent. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Isolation
open Subgroup Separation Cross
universe u v w z
variable {G : Type u} [Group G] {W : Type u} [Group W] {π : G →* W}
    {H U : Subgroup G} {p l a b : ℕ}

def Avoids (H : Subgroup G) (p a : ℕ) :=
  ∀ {M : Type u} [AddCommGroup M] [Finite M] {l : ℕ}, Nat.Coprime p l →
    Small M l a → ∀ ρ : Rep G M, H ≤ ρ.ker

theorem Target.lift [Finite G] (t : Target W p a) (h : Function.Surjective π) :
    ∃ H : Subgroup G, H.map π = ⊤ ∧ Perfect H ∧ Avoids H p a := by
  obtain ⟨H,m⟩ := restrict_essential h
  have pf := m.perfect t.perfect
  haveI := m.nil
  refine ⟨H,?_,?_,?_⟩
  · have e := map_top_of_surjective _ m.full
    rwa [←map_map,←MonoidHom.range_eq_map,range_subtype] at e
  · have e := pf.image H.subtype
    rwa [←MonoidHom.range_eq_map,range_subtype] at e
  intro M _ _ l cop sm ρ
  have e := Gap.kernel m.full cop t.gap pf sm (ρ.comp H.subtype)
  intro x k
  exact show (⟨x,k⟩ : H) ∈ (ρ.comp H.subtype).ker from by rw [e]; trivial

theorem Target.no_section [Finite G] (t : Target W p a) (h : Function.Surjective π)
    {M : Type u} [AddCommGroup M] [Finite M] (cop : Nat.Coprime p l)
    (small : Small M l a) (ρ : Rep G M) (faith : Function.Injective ρ) :
    Subsingleton W := by
  obtain ⟨H,e,_,avoids⟩ := t.lift h
  have k := avoids cop small ρ
  rw [(MonoidHom.ker_eq_bot_iff ρ).mpr faith,le_bot_iff] at k
  rw [k,Subgroup.map_bot] at e
  apply subsingleton_of_forall_eq 1
  intro x
  exact Subgroup.mem_bot.mp (e.symm ▸ Subgroup.mem_top x)

end QIso.Isolation

