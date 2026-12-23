import Quasigroup.SmallerPrice
import Quasigroup.OrbitBlocks

/-! The two induction steps. The small-order case is paid for by
counting images of generators. The permutation cost uses only SolubleExp. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Soluble.Linear
open Subgroup Factors
universe u

open Cross Finset
variable {E : Type u} [Group E] [Finite E] [Nontrivial E]
    {H : Subgroup (MulAut E)} [IsSolvable H] {p : ℕ}

theorem primitive_step (ih : Below.{u} (Nat.card E))
    (e : Elementary E p) (irr : Irreducible H) (prim : IsEmpty (DirectBlocks H)) :
    bits H ≤ 9*bits E - 4 := by
  apply in_bits
  let r := Nat.log 2 (Nat.card E)
  by_cases h : r < 9
  · exact (Nat.mul_le_mul_right _ (aut_rough E H)).trans
      (short_price (Finite.one_lt_card (α := E)) h)
  have big := le_of_not_gt h
  have lower := Nat.pow_log_le_self 2 (Nat.card_pos (α := E)).ne'
  have less := (square_small big).trans_le lower
  letI : CommGroup E := { ‹Group E› with mul_comm := e.comm }
  have card : Nat.card (Additive E) = Nat.card E := Nat.card_congr Additive.toMul
  have size : Small (Additive E) p (r+1) := by
    constructor
    · intro x
      apply Additive.toMul.injective
      rw [toMul_nsmul,e.exponent]
      rfl
    rw [card]
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le
  have v := ih.unsplit (underlying_faith H) (primitive_unsplit irr prim) size card less
  exact (Nat.mul_le_mul_right _ v).trans (big_price big lower)

omit [Nontrivial E] in
theorem permuted_step (ih : Below.{u} (Nat.card E))
    (e : Elementary E p) (irr : Irreducible H) (D : DirectBlocks H) :
    bits H ≤ 9*bits E - 4 := by
  have pos : linearWeight.Positive := Weight.plus_positive index_positive
  haveI := solvable_of_surjective D.perm.rangeRestrict_surjective
  have perm := permutation_exp D.perm.range
  rw [perm_soluble,←linear_soluble] at perm
  have c (i : D.I) : linearWeight.total (D.part i).range ≤ 9*bits (D.V i) - 4 := by
    haveI := solvable_of_surjective (D.action i).rangeRestrict_surjective
    refine (D.local_charge pos i).trans ?_
    rw [linear_soluble]
    exact ih _ (D.smaller i) p (e.image _ (D.onto i)) _ (D.local_irreducible irr i)
  have total := (Weight.subdirect pos univ D.part D.detect).trans (sum_le_sum (fun i _ => c i))
  rw [sum_sub_distrib,← mul_sum,← D.size,sum_const,nsmul_eq_mul,card_univ] at total
  rw [←linear_soluble,linearWeight.image D.perm]
  exact (add_le_add total perm).trans (le_of_eq (by ring))

end QIso.Soluble.Linear
