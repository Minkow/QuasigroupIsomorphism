import Supplement.Index.Least
import Supplement.Index.PolarDegree
import Supplement.Index.Isometries

/-!
# Comparing the order and the least index of a polar quotient

A chart with two dimensions left over suffices. No assumption
about simplicity of arbitrary form groups is used.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement.PolarIndex
open Module Submodule Polar Isometry
universe v
variable {K V : Type v} [Field K] [AddCommGroup V] [Module K V]
  [Finite K] [Finite V]
open Subgroup Overlap
variable {O : Model K V}
  {T : Type v} [Group T]

theorem order (e : T ≃* Projectivization (fullGroup O)) :
    Nat.card T ^ 2 ≤ Nat.card K ^ (finrank K V * (finrank K V+1)) := by
  letI := Implementer.finiteLinear K V
  have a : Nat.card T ≤ Nat.card O.B.iso := by
    rw [Nat.card_congr e.toEquiv]
    exact (Nat.card_le_card_of_surjective _ (QuotientGroup.mk'_surjective
      (center (Recognition.Derived O)))).trans (Subgroup.card_le_of_le
        (show Recognition.Derived O ≤ O.B.iso from fun _ t => (Recognition.inside O t).1))
  exact (Nat.pow_le_pow_left a 2).trans (Index.form_order O.B)

variable [Finite T] [IsSimpleGroup T]

theorem minimum (h : 7 ≤ finrank K V) (e : T ≃* Projectivization (fullGroup O)) :
    Nat.card K ^ (max 2 (finrank K V - 6)) ≤ leastIndex T := by
  obtain ⟨X,_,ρ,k,t⟩ := Index.least T
  exact (Index.Isometric.lower h (ρ.comp e.symm.toMonoidHom) (k.comp e.symm.injective)).trans_eq t

theorem margin {n : ℕ} (lo : 7 ≤ n) (hi : n ≤ 31) :
    n*(n+1) ≤ max 2 (n-6)*40 := by
  rcases eq_or_lt_of_le lo with e|t
  · subst n; decide
  rw [max_eq_right (by omega : 2 ≤ n-6)]
  have a : n = 8+(n-8) := by omega
  have b : n-6 = 2+(n-8) := by omega
  have c : n-8 ≤ 23 := by omega
  rw [b]
  conv_lhs => rw [a]
  nlinarith [Nat.mul_le_mul_left (n-8) c]

theorem medium (lo : 7 ≤ finrank K V) (hi : finrank K V ≤ 31)
    (e : T ≃* Projectivization (fullGroup O)) :
    Nat.card T ≤ leastIndex T ^ 20 := by
  have a := (order e).trans (Nat.pow_le_pow_right Nat.card_pos (margin lo hi))
  rw [pow_mul] at a
  have b := a.trans (Nat.pow_le_pow_left (minimum lo e) 40)
  apply le_of_not_gt
  intro k
  have r := Nat.pow_lt_pow_left k (by decide : 2 ≠ 0)
  rw [←pow_mul] at r
  exact r.not_ge b

end QIso.Supplement.PolarIndex
