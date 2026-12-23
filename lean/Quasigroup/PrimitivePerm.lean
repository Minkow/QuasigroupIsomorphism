import Quasigroup.AltSimple
import Quasigroup.AbelianCost

/-!
# Permutation actions on a primitive set

The external inequality is Maróti, Corollary 1.2. We use only its
weak version with base four, which covers small degrees directly.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Factors
open Subgroup Diagonal Equiv MulAction
universe u

def PrimitiveOrder := ∀ (α : Type u) [Fintype α] [DecidableEq α]
    (J : Subgroup (Perm α)), 5 ≤ Fintype.card α → IsPreprimitive J α →
    ¬ alternatingGroup α ≤ J → Nat.card J ≤ 4^Fintype.card α

theorem bits_of_four {G : Type u} [Group G] [Finite G] {m : ℕ} (hc : Nat.card G ≤ 4^m) :
    bits G ≤ 2*m := by
  have h : (Nat.card G : ℝ) ≤ ((2:ℝ)^2)^m := by
    rw [show (2:ℝ)^2 = 4 by norm_num]
    exact_mod_cast hc
  have e := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
    (Nat.cast_pos.mpr Nat.card_pos) h
  rw [Real.logb_pow,Real.logb_pow,Real.logb_self_eq_one (by norm_num)] at e
  unfold bits
  push_cast at e
  linarith

variable {α : Type u} [Fintype α] [DecidableEq α] (J : Subgroup (Perm α))

theorem alt_nonab (h5 : 5 ≤ Fintype.card α) : Nonabelian (alternatingGroup α) := by
  letI := alternatingGroup.nontrivial_of_three_le_card (α := α) (by omega)
  by_contra ab
  have h : Subgroup.center (alternatingGroup α) = ⊤ := by
    apply top_unique
    intro x _
    exact Subgroup.mem_center_iff.mpr (fun y => by
      by_contra ne
      exact ab ⟨y,x,ne⟩)
  rw [alternatingGroup.center_eq_bot (by rw [Nat.card_eq_fintype_card]; omega)] at h
  exact bot_ne_top h

theorem alt_perm_weight (h5 : 5 ≤ Fintype.card α) :
    permWeight.total (alternatingGroup α) = Fintype.card α := by
  letI := alt_simple h5
  have h := alt_nonab h5
  have alt : Alternating (alternatingGroup α) (Fintype.card α) :=
    ⟨h5,⟨(Fintype.equivFin α).altCongrHom⟩⟩
  rw [permWeight,Weight.account,xi_simple h,sub_self,add_zero]
  exact (omega_simple (G := alternatingGroup α)).trans (factor_alt h alt)

theorem contains_alt (h5 : 5 ≤ Fintype.card α) (le : alternatingGroup α ≤ J) :
    permWeight.total J ≤ Fintype.card α + (1:ℝ) := by
  let f := Perm.sign.comp J.subtype
  let e : f.ker ≃* alternatingGroup α := subgroupOfEquivOfLe le
  have ker : permWeight.total f.ker = Fintype.card α :=
    (permWeight.congr e).trans (alt_perm_weight h5)
  have eq := permWeight.extension (QuotientGroup.mk' f.ker)
    (QuotientGroup.mk'_surjective f.ker)
  rw [QuotientGroup.ker_mk',ker] at eq
  have bound : Nat.card (J ⧸ f.ker) ≤ 2 := by
    have b := Nat.card_le_card_of_injective _ (QuotientGroup.kerLift_injective f)
    exact b.trans (by rw [Nat.card_eq_fintype_card,Fintype.card_units_int])
  have last := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
    (Nat.cast_pos.mpr (Nat.card_pos (α := J ⧸ f.ker)))
    (show (Nat.card (J ⧸ f.ker) : ℝ) ≤ 2 by exact_mod_cast bound)
  rw [Real.logb_self_eq_one (by norm_num)] at last
  rw [eq]
  exact add_le_add le_rfl ((perm_bits _).trans last)

omit [DecidableEq α] in
theorem primitive_perm (order : PrimitiveOrder.{u}) [Nontrivial J]
    (prim : IsPreprimitive J α) :
    permWeight.total J ≤ 4*((Fintype.card α : ℝ)-1) := by
  have low : 1 < Fintype.card α := by
    by_contra! h
    haveI : Subsingleton α := ⟨Fintype.card_le_one_iff.mp h⟩
    exact (not_subsingleton J) inferInstance
  have two : (2:ℝ) ≤ Fintype.card α := by exact_mod_cast low
  by_cases alt : 5 ≤ Fintype.card α ∧ alternatingGroup α ≤ J
  · linarith [contains_alt J alt.1 alt.2]
  have h : Nat.card J ≤ 4^Fintype.card α := by
    by_cases large : 5 ≤ Fintype.card α
    · exact order _ J large prim (fun le => alt ⟨large,le⟩)
    have a := J.card_le_card_group
    rw [Nat.card_perm,Nat.card_eq_fintype_card (α := α)] at a
    exact a.trans ((Nat.factorial_le_pow _).trans
      (Nat.pow_le_pow_left (by omega : Fintype.card α ≤ 4) _))
  linarith [(perm_bits _).trans (bits_of_four h)]

end QIso.Factors
