import Quasigroup.CutAdjust

/-! Two rows with different preimages of their centers are independent. This holds in the original groups, before passage to simple quotients. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Cut
open Subgroup Factors Separation Moving
universe u v w z
variable {G : Type u} [Group G] {W : Type v} [Group W] {f : G →* W}
  {H U V : Subgroup G} {m n : ℕ}

open Separation.Extension
variable {I : Type w} {X : I → Type v} [∀ i, Group (X i)] (π : ∀ i, G →* X i)

variable (q : ∀ i, Component (X i)) (onto : ∀ i, Function.Surjective (π i))

theorem swap_sur {A : Type w} [Group A] {r : G →* A} (onto : Function.Surjective f)
    (full : f.ker.map r = ⊤) : r.ker.map f = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨g,rfl⟩ := onto x
  obtain ⟨k,a,b⟩ := mem_map.mp (full.symm ▸ mem_top (r g))
  refine ⟨g*k⁻¹,?_,?_⟩
  · change g*k⁻¹ ∈ r.ker
    rw [MonoidHom.mem_ker,map_mul,map_inv,b,mul_inv_cancel]
  rw [map_mul,map_inv,MonoidHom.mem_ker.mp a,inv_one,mul_one]

include q onto

theorem coincidence (i j : I) (e : (π j).ker.map (π i) ≠ ⊤) :
    scalar π i = scalar π j := by
  have t (k : I) : (⊤ : Subgroup G).map (π k) = ⊤ := map_top_of_surjective _ (onto k)
  apply le_antisymm
  · apply forced π q t j i
    rw [top_inf_eq]
    exact fun h => e (swap_sur (onto i) h)
  apply forced π q t i j
  rwa [top_inf_eq]

theorem different {i j : I} (ne : scalar π i ≠ scalar π j) :
    (π j).ker.map (π i) = ⊤ := by
  by_contra h
  exact ne (coincidence π q onto i j h)

theorem trivial_row {i : I} (h : scalar π i = ⊤) : Subsingleton (X i) := by
  have c : (⊤ : Subgroup (X i)) ≤ center (X i) := by
    rw [←map_top_of_surjective (π i) (onto i)]
    exact map_le_iff_le_comap.mpr h.ge
  have z : (⊤ : Subgroup (X i)) = ⊥ := by
    rw [←show ⁅(⊤ : Subgroup (X i)),⊤⁆ = ⊤ from (q i).perfect]
    exact le_bot_iff.mp (central_iff.mpr c)
  exact ⟨fun x y => (mem_bot.mp (z ▸ mem_top x : x ∈ (⊥ : Subgroup (X i)))).trans
    (mem_bot.mp (z ▸ mem_top y : y ∈ (⊥ : Subgroup (X i)))).symm⟩

end QIso.Cut

