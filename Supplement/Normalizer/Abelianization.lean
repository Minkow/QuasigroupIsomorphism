import Supplement.Normalizer.Support

/-!
# Counting the full group relative to its derived group
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Isometry
open Module Polar Subgroup
universe v

theorem derived_count {G : Type v} [Group G] (J : Subgroup G) [Finite J]
    {s : Set J} (gen : Subgroup.closure s = ⊤) (T : Subgroup J)
    (move : ∀ x ∈ s, ∃ a : J, a*x*a⁻¹ ∈ T) :
    Nat.card J ≤ Nat.card T * Nat.card (⁅J,J⁆ : Subgroup G) := by
  let D := _root_.commutator J
  let π := QuotientGroup.mk' D
  have eq : D.map J.subtype = (⁅J,J⁆ : Subgroup G) := by
    change (⁅(⊤ : Subgroup J),⊤⁆ : Subgroup J).map J.subtype = _
    rw [map_commutator,←MonoidHom.range_eq_map,range_subtype]
  have le : ⊤ ≤ (T.map π).comap π := by
    rw [←gen]
    apply (Subgroup.closure_le _).mpr
    intro x hx
    obtain ⟨a,ha⟩ := move x hx
    have m : ⁅a,x⁆ ∈ D := commutator_mem_commutator (mem_top _) (mem_top _)
    have r : π ⁅a,x⁆ = 1 := by
      rw [←MonoidHom.mem_ker,show π.ker = D from QuotientGroup.ker_mk' D]
      exact m
    refine mem_map.mpr ⟨_,ha,?_⟩
    rw [commutatorElement_def,map_mul π _ x⁻¹,map_inv,mul_inv_eq_one] at r
    exact r
  have onto : Function.Surjective (fun t : T => π t.val) := by
    intro y
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective D y
    obtain ⟨t,m,h⟩ := mem_map.mp (show π x ∈ T.map π from le (mem_top x))
    exact ⟨⟨t,m⟩,h⟩
  rw [←eq,card_subtype,←D.index_mul_card,D.index_eq_card]
  exact Nat.mul_le_mul_right _ (Nat.card_le_card_of_surjective _ onto)

variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V] [Finite K] [Finite V]

theorem derived_bound (O : Model K V) (hi : 35 < finrank K V) :
    Nat.card (fullGroup O) ≤ Nat.card V *
      Nat.card (⁅fullGroup O,fullGroup O⁆ : Subgroup (V ≃ₗ[K] V)) := by
  letI := Implementer.finiteLinear K V
  letI : FiniteDimensional K V := Module.Finite.of_finite
  obtain ⟨U,h,fit⟩ := universal_support O hi
  have move (g : fullGroup O) (small : g ∈ smallSet O) :
      ∃ a : fullGroup O, a*g*a⁻¹ ∈ supported O U := by
    obtain ⟨u,v,t⟩ := small
    obtain ⟨a,x,y⟩ := fit u v
    exact ⟨a,plane_image t a x y⟩
  refine (derived_count _ (generates O) (supported O U) move).trans (Nat.mul_le_mul_right _ ?_)
  refine (support_bound O U).trans ?_
  rw [Module.natCard_eq_pow_finrank (K := K) (V := V)]
  exact Nat.pow_le_pow_right Nat.card_pos ((Nat.pow_le_pow_left h 2).trans (by omega))

end QIso.Supplement.Isometry
