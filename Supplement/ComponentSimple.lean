import Supplement.ComponentOrbit

/-!
# Simplicity and multiplicity of the components
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Index.Component
open Subgroup Socle Diagonal Separation
universe v
variable {G F : Type v} [Group G] [Group F] {S : Subgroup F}

theorem normalizes {T : Subgroup G} {x : G} (h : ∀ y ∈ T, x*y = y*x) :
    x ∈ T.normalizer := by
  apply mem_normalizer_iff.mpr
  intro y
  constructor
  · intro hy
    rwa [h _ hy,mul_inv_cancel_right]
  intro hy
  have e := h _ hy
  rw [inv_mul_cancel_right] at e
  rwa [mul_left_cancel e] at hy

theorem simple (a : Atom S) (i : Component S) : IsSimpleGroup i.val := by
  refine Subgroup.isSimpleGroup_iff.mpr ⟨i.property.nonzero,?_⟩
  intro T le n
  by_cases z : T = ⊥
  · exact Or.inl z
  have norm : T.Normal := by
    apply normalizer_eq_top_iff.mp
    apply all_top a i
    intro j
    by_cases h : j = i
    · rw [h]
      exact (normal_subgroupOf_iff_le_normalizer le).mp n
    intro x hx
    exact normalizes fun _ hy => commute h hx (le hy)
  exact Or.inr (le_antisymm le (i.property.minimal T norm le z))

theorem multiple [Finite F] (a : Atom S) (ns : ¬IsSimpleGroup S) :
    2 ≤ Nat.card (Component S) := by
  obtain ⟨i⟩ := nonempty a
  have e : ∃ j : Component S, i ≠ j := by
    by_contra! h
    have t : i.val = ⊤ := all_top a i (fun j => by rw [h j])
    have r := simple a i
    rw [t] at r
    exact ns topEquiv.symm.isSimpleGroup
  obtain ⟨j,h⟩ := e
  letI : Nontrivial (Component S) := ⟨i,j,h⟩
  exact Finite.one_lt_card

theorem perfect (a : Atom S) (na : Nonabelian S) : Perfect (⊤ : Subgroup S) := by
  letI := a.normal
  have n : (⁅S,S⁆ : Subgroup F) ≠ ⊥ := by
    intro h
    obtain ⟨x,y,e⟩ := na
    have d := commutator_mem_commutator x.property y.property
    rw [h,mem_bot,commutatorElement_eq_one_iff_mul_comm] at d
    exact e (Subtype.ext d)
  apply Subgroup.map_injective S.subtype_injective
  rw [map_commutator,←MonoidHom.range_eq_map,S.range_subtype]
  exact le_antisymm (commutator_le_self S)
    (a.minimal _ (commutator_normal _ _) (commutator_le_self S) n)

theorem image_perfect (a : Atom S) (na : Nonabelian S) (i : Component S) :
    Perfect (⊤ : Subgroup (i.val.map S.subtype)) := by
  let e := i.val.equivMapOfInjective S.subtype S.subtype_injective
  have h := (perfect i.property (nonabelian a na i)).image e.toMonoidHom
  rwa [map_top_of_surjective _ e.surjective] at h

theorem same_order (a : Atom S) (na : Nonabelian S) (i j : Component S) :
    Nat.card i.val = Nat.card j.val := by
  obtain ⟨g,rfl⟩ := conjugate a na i j
  exact Nat.card_congr (i.transport (turn a g)).toEquiv

end QIso.Supplement.Index.Component
