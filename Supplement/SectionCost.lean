import Supplement.ComponentDimension

/-!
# The centralizer dichotomy

All sections of small algebra dimension admit the same cost bound.
If the dimension exceeds that of the module, the centralizer in the
entire linear kernel is small. The group order then forces the section
to be nonabelian simple.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.Matrix.Frame
open Module Subgroup Socle Diagonal Index Clifford
universe v
variable {K V F : Type v} [Field K] [AddCommGroup V] [Module K V] [Group F]
  {P : Subgroup (AddAut V)} {A : Frame P K} {f : P →* F} {S : Subgroup F}
  [Finite V] [Nontrivial V] [Finite K] [Finite F]

namespace Projection
variable (B : Projection A f)
  (irr : (motion P.subtype ⊤).Irreducible)
  (prim : (motion P.subtype ⊤).Primitive)
  (two : Factors.PairGeneration.{v})
  (a : Atom S) (sub : S.comap f ≤ A.H)

include B irr prim a sub two

theorem small_cost {Y : Subgroup P} (le : Y ≤ A.H) :
    Nat.card Y ≤ Nat.card K ^ (6 * A.width (S.comap f)) *
      Nat.card (cut Y (S.comap f)) := by
  have hq : 2 ≤ Nat.card K := Finite.one_lt_card
  by_cases na : Nonabelian S
  · apply (B.perfect_cut a.normal sub le (Component.perfect a na)).trans
    apply Nat.mul_le_mul_right
    by_cases si : IsSimpleGroup S
    · have t := (Nat.card_le_card_of_surjective _ (B.surj S)).trans (A.group_order sub)
      have b := (aut_two two na).trans (Nat.pow_le_pow_left t 2)
      rw [←pow_mul] at b
      exact b.trans (Nat.pow_le_pow_right (by omega) (by omega))
    exact (B.multiple_bound irr prim a na sub si two).1
  exact (B.log_cut a.normal sub le).trans
    (Nat.mul_le_mul_right _ (log_small Nat.card_pos (B.abelian_width a.normal sub na) hq))

omit B two [Finite F] in
theorem centralizer_size (large : finrank K V < A.width (S.comap f)) :
    Nat.card (cut A.H (S.comap f)) ≤ Nat.card K ^ finrank K V := by
  have h := (A.consume irr prim (a.normal.comap f) sub
    (D := cut A.H (S.comap f)) inf_le_left inf_le_right).trans (A.width_le _)
  have t : A.width (cut A.H (S.comap f)) ≤ finrank K V := by
    by_contra! b
    exact h.not_gt (by rw [sq]; exact Nat.mul_lt_mul_of_lt_of_lt large b)
  exact (A.group_order (N := cut A.H (S.comap f)) inf_le_left).trans
    (Nat.pow_le_pow_right Nat.card_pos t)

theorem large_lift (outer : OuterIndexInput.{v}) (big : Nat.card V ^ 40 < Nat.card P)
    (large : finrank K V < A.width (S.comap f)) : Cheap P (Nat.card V) := by
  letI : FiniteDimensional K V := Module.Finite.of_finite
  have hq : 2 ≤ Nat.card K := Finite.one_lt_card
  have hd : 0 < finrank K V := finrank_pos
  have eq : Nat.card V = Nat.card K ^ finrank K V := Module.natCard_eq_pow_finrank
  have low := centralizer_size irr prim a sub large
  rw [eq] at big ⊢
  have reject (t : Nat.card A.H ≤ Nat.card K ^ (24 * finrank K V) *
      Nat.card (cut A.H (S.comap f))) : False := discard hq hd A.index big low t
  by_cases na : Nonabelian S
  · by_cases si : IsSimpleGroup S
    · have c := B.simple_cost outer a.nonzero a.normal sub na
      rw [eq] at c
      exact lift_index na _ (a.normal.comap f) _ (B.surj S) (B.central sub)
        (afford hq hd A.index low c)
    exact (reject ((B.perfect_cut a.normal sub le_rfl (Component.perfect a na)).trans
      (Nat.mul_le_mul_right _ (B.multiple_bound irr prim a na sub si two).2))).elim
  have bound := (B.abelian_width a.normal sub na).trans (A.width_le _)
  exact (reject ((B.log_cut a.normal sub le_rfl).trans
    (Nat.mul_le_mul_right _ (log_large Nat.card_pos bound hq)))).elim

end Projection
end QIso.Supplement.Matrix.Frame
