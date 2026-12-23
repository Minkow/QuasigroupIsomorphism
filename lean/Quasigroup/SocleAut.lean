import Quasigroup.MassConversion

/-!
# Automorphisms of the reduced socle

Every automorphism first permutes the simple kernels. After fixing
these, it is specified by two images on each corresponding simple
quotient. This counts the factors with multiplicity, including unequal
sizes and a possible empty product.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Factors
open Subgroup Coordinate Diagonal Finset Equiv
universe u
variable {U G : Type u} [Group U] [Group G]

def PairGeneration := ∀ (T : Type u) [Group T] [Finite T] [IsSimpleGroup T],
  Nonabelian T → ∃ x y : T, Subgroup.closure {x,y} = ⊤

theorem pair_images (two : PairGeneration.{u}) [Finite U] [IsSimpleGroup U]
    (na : Nonabelian U) : bits (MulAut U) ≤ 2*bits U := by
  obtain ⟨x,y,gen⟩ := two U na
  let f : MulAut U → U × U := fun e => (e x,e y)
  have hi : Function.Injective f := by
    intro e d he
    apply MulEquiv.toMonoidHom_injective
    apply MonoidHom.eq_of_eqOn_dense gen
    intro a ha
    rcases ha with rfl|h
    · exact congrArg Prod.fst he
    · obtain rfl : a = y := h
      exact congrArg Prod.snd he
  have hc := Nat.card_le_card_of_injective _ hi
  rw [Nat.card_prod,← sq] at hc
  have le := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
    (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_le.mpr hc)
  rw [Nat.cast_pow,Real.logb_pow,Nat.cast_ofNat] at le
  exact le

namespace Coordinate

theorem fixed_map (e : (permute U).ker) (i : Coordinate U) :
    i.K.map e.val.toMonoidHom = i.K := by
  have eq : pull e.val⁻¹ i = i := DFunLike.congr_fun (MonoidHom.mem_ker.mp e.property) i
  ext x
  rw [Subgroup.mem_map_equiv]
  exact (mem_pull e.val⁻¹ i x).symm.trans (by rw [eq])

def quotientAction (e : (permute U).ker) (i : Coordinate U) : MulAut i.Factor :=
  QuotientGroup.congr i.K i.K e.val (fixed_map e i)

theorem quotientAction_injective (separate : Function.Injective (evaluate U)) :
    Function.Injective (quotientAction (U := U)) := by
  intro e d h
  apply Subtype.ext
  apply MulEquiv.ext
  intro x
  apply separate
  funext i
  exact DFunLike.congr_fun (congrFun h i) (i.proj x)

theorem fixed_bits [Finite U] (separate : Function.Injective (evaluate U))
    (two : PairGeneration.{u}) :
    bits (permute U).ker ≤ 2*∑ i : Coordinate U, bits i.Factor := by
  have h := Nat.card_le_card_of_injective _ (quotientAction_injective separate)
  rw [Nat.card_pi] at h
  have bound := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
    (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_le.mpr h)
  rw [Nat.cast_prod,Real.logb_prod _ _ (fun _ _ => (Nat.cast_pos.mpr Nat.card_pos).ne')] at bound
  rw [mul_sum]
  exact bound.trans (sum_le_sum fun i _ => pair_images two i.nonab)

end Coordinate

theorem perm_bits_bound {I : Type u} [Fintype I] {b : ℝ} (h : (Fintype.card I : ℝ) ≤ b)
    (J : Subgroup (Perm I)) : bits J ≤ b*Real.logb 2 (2+b) := by
  have pos : 0 ≤ b := (Nat.cast_nonneg _).trans h
  have hc := J.card_le_card_group
  rw [Nat.card_perm,Nat.card_eq_fintype_card (α := I)] at hc
  have le : (Nat.card J : ℝ) ≤ (2+b)^Fintype.card I := by
    refine le_trans ?_ (pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith : (Fintype.card I:ℝ) ≤ 2+b) _)
    exact_mod_cast hc.trans (Nat.factorial_le_pow _)
  have e := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2)
    (Nat.cast_pos.mpr Nat.card_pos) le
  rw [Real.logb_pow] at e
  exact e.trans (mul_le_mul_of_nonneg_right h (Real.logb_nonneg (by norm_num) (by linarith)))

theorem Reduced.aut_cost [Finite G] (h : Reduced G) (two : PairGeneration.{u}) {b : ℝ}
    (bound : xi G ≤ b) :
    bits (MulAut (socle G)) ≤ b * (2 + Real.logb 2 (2 + b)) := by
  let π := permute (socle G)
  have le := (xi_subgroup (socle G)).trans bound
  have count := h.count.trans ((omega_le_xi _).trans le)
  have m := (section_bound nonab (socle G) (evaluate _) Coordinate.surjective).trans bound
  have k := (fixed_bits h.separate two).trans (mul_le_mul_of_nonneg_left m (by norm_num))
  have t := perm_bits_bound count π.range
  have e := bits_extension π.rangeRestrict π.rangeRestrict_surjective
  rw [MonoidHom.ker_rangeRestrict] at e
  rw [e]
  exact (add_le_add k t).trans (le_of_eq (by ring))

end QIso.Factors
