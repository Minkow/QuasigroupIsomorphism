import Quasigroup.NormalWitness

/-! Test simplicity of a central quotient via inverse images. A nontrivial simple central quotient here is automatically nonabelian. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Special
open Subgroup
universe u

theorem simple_center {G : Type u} [Group G] (ne : center G ≠ ⊤)
    (c : ∀ N : Subgroup G, N.Normal → N ≠ ⊤ → N ≤ center G) :
    IsSimpleGroup (G ⧸ center G) := by
  let f := QuotientGroup.mk' (center G)
  have ker : f.ker = center G := QuotientGroup.ker_mk' _
  have sur : Function.Surjective f := QuotientGroup.mk'_surjective _
  letI : Nontrivial (G ⧸ center G) := by
    have ex : ∃ g : G, g ∉ center G := by
      by_contra! h
      exact ne (top_unique fun g _ => h g)
    obtain ⟨g,hg⟩ := ex
    refine ⟨f g,1,fun e => hg ?_⟩
    rwa [←ker,MonoidHom.mem_ker]
  refine ⟨fun H _ => ?_⟩
  by_cases top : H.comap f = ⊤
  · exact Or.inr (comap_injective sur (top.trans (comap_top _).symm))
  left
  apply bot_unique
  intro x hx
  obtain ⟨g,rfl⟩ := sur x
  exact mem_bot.mpr (MonoidHom.mem_ker.mp
    (ker.symm ▸ c _ inferInstance top (show g ∈ H.comap f from hx)))

end QIso.Special

