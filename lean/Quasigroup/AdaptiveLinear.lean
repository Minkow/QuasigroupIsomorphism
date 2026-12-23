import Quasigroup.AdaptiveRows
import Quasigroup.SelectedSlots
import Quasigroup.ShapeCount

/-! Complete linear tuple tables of polynomial total length in the
number of original positions. No allocation of a common maximum
shape, or computation of the projected point stabilizers, is required. -/
noncomputable section
set_option autoImplicit false
open scoped Classical Matrix
namespace QIso.SmallIndex
open Matrix (SpecialLinearGroup)
open BlockTest BlockTest.Standard
attribute [local instance] naturalAction contra
universe u v w t r
variable {I : Type t} [Fintype I]
open PairedProjection Position Short
variable (K : I → Type u) [∀ i, Field (K i)] [∀ i, Finite (K i)]
  (N : I → Type v) [∀ i, Fintype (N i)] [∀ i, DecidableEq (N i)]
variable {X : Type w} [MulAction (ProductGroup K N) X]
    [DecidableEq X] [∀ i s, Fintype (Slot K N i s)] [∀ i s, DecidableEq (Slot K N i s)]
    (S : ∀ i, List (SpecialLinearGroup (N i) (K i))) (ys : ∀ i s, List (Slot K N i s))
    (x : X)
variable [Finite X] (b : I → ℝ)
   (gen : ∀ i, groupOf (S i) = ⊤) (full : ∀ i s y, y ∈ ys i s)
   (nonneg : ∀ i, 0 ≤ b i) (large : ∀ i, 200*(1+b i) ≤ Fintype.card (N i))
   (idx : ∀ i, Real.logb (Nat.card (K i)) (Nat.card X) ≤ b i*Fintype.card (N i))
include gen full nonneg large idx

set_option exponentiation.threshold 700 in
theorem row_size : Nat.card (Domain K N S ys x) ≤ Nat.card X ^ 672 :=
  (budget K N S ys x b gen full nonneg large idx).2.2.1.trans
    (Nat.pow_le_pow_left (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective) _)

set_option exponentiation.threshold 700 in
theorem table_cells [Fintype X] :
    (∑ x : X, Nat.card (Domain K N S ys x)) ≤ Nat.card X ^ 673 := by
  have h := Finset.sum_le_card_nsmul Finset.univ (fun x : X => Nat.card (Domain K N S ys x))
    (Nat.card X ^ 672) (fun x _ => row_size K N S ys x b gen full nonneg large idx)
  rw [Finset.card_univ,←Nat.card_eq_fintype_card,smul_eq_mul,←pow_succ'] at h
  exact h

set_option exponentiation.threshold 700 in
theorem trials (nd : ∀ i j, (ys i j).Nodup) :
    ∑ i, ∑ j ∈ Finset.range (lengthAt K N S ys x i + 1), (ys i j).length ≤
      Fintype.card I * (2 * Nat.card X ^ 672) := by
  have pos (i : I) : 0 < Fintype.card (N i) := by
    have h : (0:ℝ) < Fintype.card (N i) := by linarith [large i,nonneg i]
    exact_mod_cast h
  exact (count_candidates K N _ ys nd pos).trans
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (row_size K N S ys x b gen full nonneg large idx)))

set_option exponentiation.threshold 700 in
theorem arity {m D : ℕ} (bits : ∀ i, 2^m ≤ Nat.card (K i) ^ Fintype.card (N i))
    (size : Nat.card X ≤ 2^D) :
    m * (∑ i, 2*lengthAt K N S ys x i) ≤ D*672 := by
  apply (Nat.pow_le_pow_iff_right (show 1 < 2 by decide)).mp
  rw [pow_mul 2 D]
  exact (count_arity K N _ _ bits).trans ((row_size K N S ys x b gen full nonneg large idx).trans
    (Nat.pow_le_pow_left size _))

open Glue
theorem adaptive_reduction
    [∀ x : X, Fintype (Domain K N S ys x)] [∀ x : X, DecidableEq (Domain K N S ys x)]
    (T : List (ProductGroup K N)) {C : Type r} (c d : X → C)
    (Q : ProductGroup K N → Prop) (inside : ∀ g, Q g → g ∈ groupOf T)
    (answer : Reply (ProductGroup K N)) :
    let w := selected K N S ys (X := X)
    answer.Correct (fun g => Q g ∧ ∀ x v, rows T w c x v = rows T w d x (g • v)) ↔
    answer.Correct (fun g => Q g ∧ ∀ x, c x = d (g • x)) := by
  refine rows_reply T (selected K N S ys (X := X)) ?_ c d Q inside answer
  intro x g _
  exact combined K N S ys x b gen full nonneg large idx g

end QIso.SmallIndex
