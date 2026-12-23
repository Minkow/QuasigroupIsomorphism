import Quasigroup.WeightProjections

/-!
# Charging cyclic factors too

Adding log order on the cyclic simple factors costs exactly log order
minus Ξ. One permutation induction then covers the order of a soluble
image as well as the weight of any image.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Factors
open Diagonal Subgroup
universe u v
variable {G H : Type u} [Group G] [Group H] [fG : Finite G] [Finite H]

theorem bits_extension {T : Type v} [Group T] [Finite T] (q : G →* T)
    (hq : Function.Surjective q) : bits G = bits q.ker + bits T := by
  unfold bits
  rw [q.ker.card_eq_card_quotient_mul_card_subgroup,Nat.card_congr
    (QuotientGroup.quotientKerEquivOfSurjective q hq).toEquiv,Nat.cast_mul,
    Real.logb_mul (Nat.cast_pos.mpr Nat.card_pos).ne' (Nat.cast_pos.mpr Nat.card_pos).ne',
    add_comm]

theorem xi_soluble (G : Type u) [Group G] [fin : Finite G] [sol : IsSolvable G] :
    xi G = 0 := by
  have m := omegaWeight.series G
  generalize omegaWeight.total G = a at m
  revert fin sol
  induction m with
  | nil =>
    intro _ _
    exact xi_abelian (fun _ _ => Subsingleton.elim _ _)
  | @step G T _ _ _ _ q onto _ ih =>
    intro fin sol
    letI := Finite.of_surjective _ onto
    have h := (IsSimpleGroup.comm_iff_isSolvable (G := T)).mpr (solvable_of_surjective onto)
    rw [xi_extension q onto,xi_abelian h,ih,zero_add]

namespace Weight

def plusCyclic (w : Weight.{u}) : Weight.{u} where
  value T _ _ := w.value T + if Nonabelian T then 0 else bits T
  iso := by
    intro G H _ _ _ _ e
    rw [w.iso e,comm_iso e,bits,bits,Nat.card_congr e.toEquiv]

theorem account (w : Weight.{u}) :
    w.plusCyclic.total G = w.total G + (bits G - xi G) := by
  have m := w.plusCyclic.series G
  generalize w.plusCyclic.total G = b at m ⊢
  revert fG
  induction m with
  | nil =>
    intro _
    rw [(w.series _).trivial,xi_abelian (fun _ _ => Subsingleton.elim _ _)]
    simp [bits,Nat.card_unique]
  | @step G T _ _ _ _ q onto _ ih =>
    intro fin
    letI := Finite.of_surjective _ onto
    rw [bits_extension q onto,xi_extension q onto,w.extension q onto,(w.series T).simple,ih]
    by_cases h : Nonabelian T
    · rw [xi_simple h]
      simp only [plusCyclic,if_pos h]
      ring
    · have ab (x y : T) : x*y = y*x := by
        by_contra ne
        exact h ⟨x,y,ne⟩
      rw [xi_abelian ab]
      simp only [plusCyclic,if_neg h]
      ring

theorem le_plusCyclic (w : Weight.{u}) : w.total G ≤ w.plusCyclic.total G := by
  rw [w.account]
  exact le_add_of_nonneg_right (sub_nonneg.mpr (xi_le_bits G))

theorem plus_positive {w : Weight.{u}} (h : w.Positive) : w.plusCyclic.Positive :=
  fun _ _ _ => (h _).trans w.le_plusCyclic

end Weight

abbrev permWeight := omegaWeight.plusCyclic
abbrev linearWeight := indexWeight.plusCyclic

theorem perm_bits (G : Type u) [Group G] [Finite G] : permWeight.total G ≤ bits G := by
  rw [permWeight,Weight.account]
  linarith [show omegaWeight.total G ≤ xi G from omega_le_xi G]

theorem linear_bits (G : Type u) [Group G] [Finite G] : linearWeight.total G ≤ bits G := by
  rw [linearWeight,Weight.account]
  have h : indexWeight.total G ≤ xi G := index_compare.2.trans (omega_le_xi G)
  linarith

theorem perm_soluble (G : Type u) [Group G] [Finite G] [IsSolvable G] :
    permWeight.total G = bits G := by
  rw [permWeight,Weight.account,xi_soluble,show omegaWeight.total G = 0 from omega_soluble G]
  ring

theorem linear_soluble (G : Type u) [Group G] [Finite G] [IsSolvable G] :
    linearWeight.total G = bits G := by
  rw [linearWeight,Weight.account,xi_soluble,show indexWeight.total G = 0 from index_soluble G]
  ring

end QIso.Factors
