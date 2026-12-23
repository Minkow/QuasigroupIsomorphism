import Mathlib.GroupTheory.Frattini
import Quasigroup.PerfectResidue

/-! A subgroup minimal among those covering the quotient. Its kernel lies in the Frattini subgroup. No solubility, simplicity or centrality hypothesis on the original kernel is used. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Isolation
open Subgroup Separation
universe u v w z
variable {G : Type u} [Group G] {W : Type u} [Group W] {π : G →* W}
    {H U : Subgroup G} {p l a b : ℕ}

structure Essential (π : G →* W) : Prop where
  full : Function.Surjective π
  minimal : ∀ U : Subgroup G, U.map π = ⊤ → U = ⊤

theorem restrict_essential [Finite G] (h : Function.Surjective π) :
    ∃ H : Subgroup G, Essential (π.comp H.subtype) := by
  letI : Finite (Subgroup G) :=
    Finite.of_injective (fun H : Subgroup G => (H : Set G)) SetLike.coe_injective
  let C := {U : Subgroup G | U.map π = ⊤}
  obtain ⟨H,m,t⟩ := (Set.toFinite C).exists_minimalFor id C
    ⟨⊤,Subgroup.map_top_of_surjective _ h⟩
  have e : H.map π = ⊤ := m
  refine ⟨H,?_,?_⟩
  · intro x
    obtain ⟨g,a,b⟩ := mem_map.mp (show x ∈ H.map π by rw [e]; trivial)
    exact ⟨⟨g,a⟩,b⟩
  intro U u
  have r : U.map H.subtype ∈ C := by
    change (U.map H.subtype).map π = ⊤
    rw [map_map,u]
  apply map_injective H.subtype_injective
  rw [←MonoidHom.range_eq_map,range_subtype]
  exact le_antisymm (map_subtype_le U) (t r (map_subtype_le U))

theorem Essential.perfect (h : Essential π) (p : Perfect (⊤ : Subgroup W)) :
    Perfect (⊤ : Subgroup G) := by
  apply h.minimal
  rw [map_commutator,map_top_of_surjective _ h.full]
  exact p

theorem Essential.inside (h : Essential π) : π.ker ≤ frattini G := by
  unfold frattini Order.radical
  refine le_iInf fun K => le_iInf fun c => ?_
  by_contra t
  have a := c.2 (K ⊔ π.ker) (lt_of_le_of_ne le_sup_left
    (fun e => t (le_sup_right.trans e.symm.le)))
  apply c.1
  apply h.minimal
  have e := congrArg (Subgroup.map π) a
  have k : π.ker.map π = ⊥ := (Subgroup.map_eq_bot_iff _).mpr le_rfl
  rwa [Subgroup.map_sup,k,sup_eq_left.mpr bot_le,map_top_of_surjective _ h.full] at e

theorem Essential.nil [Finite G] (h : Essential π) : Group.IsNilpotent π.ker := by
  haveI := frattini_nilpotent (G := G)
  exact (Group.isNilpotent_congr (subgroupOfEquivOfLe h.inside)).mp inferInstance

end QIso.Isolation

