import Quasigroup.CommutatorJoins
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Card

/-! A normal subgroup of order at most two is central.
A normal section of that size is central modulo its denominator. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Separation
open Subgroup
universe u v w
variable {G : Type u} [Group G] {H K L T : Subgroup G}

theorem two [Finite G] (h : Nat.card G ≤ 2) {x y : G} (a : x ≠ 1) (b : y ≠ 1) :
    x = y := by
  letI := Fintype.ofFinite G
  by_contra d
  have t := Finset.card_le_univ ({x,y,(1:G)} : Finset G)
  rw [Nat.card_eq_fintype_card] at h
  simp [d,a,b] at t
  omega

theorem tiny [Finite G] (H : Subgroup G) [n : H.Normal] (h : Nat.card H ≤ 2) :
    ⁅H,(⊤ : Subgroup G)⁆ = ⊥ := by
  rw [commutator_comm,commutator_eq_bot_iff_le_centralizer]
  intro g _
  apply Subgroup.mem_centralizer_iff.mpr
  intro x m
  by_cases b : x = 1
  · simp [b]
  let y : H := ⟨g*x*g⁻¹,n.conj_mem _ m _⟩
  have neq : y ≠ 1 := by
    intro eq
    have t : g*x*g⁻¹ = 1 := congrArg Subtype.val eq
    apply b
    simpa using congrArg (fun u => g⁻¹*(u*g)) t
  have e : g*x*g⁻¹ = x :=
    congrArg Subtype.val (two h neq (show (⟨x,m⟩ : H) ≠ 1 from fun q => b (congrArg Subtype.val q)))
  exact ((mul_inv_eq_iff_eq_mul).mp e).symm

theorem small_above [Finite G] (H K : Subgroup G) [H.Normal] [K.Normal]
    (h : Nat.card (H.map (QuotientGroup.mk' K)) ≤ 2) :
    ⁅H,(⊤ : Subgroup G)⁆ ≤ K := by
  have sur := QuotientGroup.mk'_surjective K
  letI : Finite (G ⧸ K) := Finite.of_surjective _ sur
  haveI := Subgroup.Normal.map (inferInstance : H.Normal) (QuotientGroup.mk' K) sur
  rw [vanishes,map_commutator,Subgroup.map_top_of_surjective _ sur]
  exact tiny _ h

end QIso.Separation
