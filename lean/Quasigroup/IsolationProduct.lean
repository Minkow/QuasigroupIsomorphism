import Quasigroup.CrossSites
import Quasigroup.PerfectSlices

/-! A fourth-power gap passes to quotients and to a finite product without loss. No comparison of abstract simple groups occurs. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Isolation
open Subgroup Separation Cross
universe u v w z
variable {G : Type u} [Group G] {W : Type u} [Group W] {π : G →* W}
    {H U : Subgroup G} {p l a b : ℕ}

structure Target (W : Type u) [Group W] (p a : ℕ) : Prop where
  perfect : Perfect (⊤ : Subgroup W)
  gap : Gap W p (a^4)

theorem Target.quotient (t : Target G p a) (h : Function.Surjective π) : Target W p a := by
  have pf := t.perfect.image π
  rw [map_top_of_surjective _ h] at pf
  refine ⟨pf,?_⟩
  intro M _ _ l cop sz ρ
  have act := t.gap cop sz (ρ.comp π)
  apply eq_top_iff.mpr
  intro w _
  obtain ⟨g,rfl⟩ := h w
  exact show g ∈ (ρ.comp π).ker from by rw [act]; trivial

theorem Target.product {I : Type u} [Finite I] {C : I → Type u} [∀ i, Group (C i)]
    (t : ∀ i, Target (C i) p a) : Target (∀ i, C i) p a := by
  refine ⟨perfect_pi (fun i => (t i).perfect),?_⟩
  intro M _ _ l cop sz ρ
  apply eq_top_iff.mpr
  rw [←Subgroup.pi_top]
  apply pi_le_iff.mpr
  intro i
  rintro _ ⟨x,_,rfl⟩
  exact show x ∈ (ρ.comp (MonoidHom.mulSingle C i)).ker from by
    rw [(t i).gap cop sz _]; trivial

end QIso.Isolation

