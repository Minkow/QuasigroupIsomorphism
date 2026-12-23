import Quasigroup.MinimizeShape

/-! No factor-count multiplier in the logarithm of a row length. The
size bound even uses the individual orbit of the point. -/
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

omit [∀ i, DecidableEq (N i)] in
theorem shape_mono {s t : I → ℕ} (le : ∀ i, s i ≤ t i) :
    Nat.card (Shape K N s) ≤ Nat.card (Shape K N t) := by
  simp only [Shape,Nat.card_pi,slot_card]
  refine Finset.prod_le_prod' fun i _ => ?_
  exact Nat.pow_le_pow_right (pow_pos Nat.card_pos _) (Nat.mul_le_mul_left _ (le i))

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
theorem budget :
    let m := lengthAt K N S ys x
    (∀ i, seek K N S ys x i = some (m i)) ∧ (∀ i, (m i : ℝ) ≤ 168*b i) ∧
    Nat.card (Shape K N m) ≤ (Nat.card (MulAction.orbit (ProductGroup K N) x))^672 ∧
    ∃ y : Shape K N m, ∀ g : ProductGroup K N, g • y = y → g • x = x := by
  let G := ProductGroup K N
  let P := MulAction.stabilizer G x
  have eq : P.index = Nat.card (MulAction.orbit G x) := by
    rw [Subgroup.index_eq_card,←Nat.card_congr (MulAction.orbitEquivQuotientStabilizer G x)]
  have le : P.index ≤ Nat.card X :=
    eq.le.trans (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective)
  have a (i : I) : Real.logb (Nat.card (K i)) P.index ≤ b i*Fintype.card (N i) := by
    refine le_trans ?_ (idx i)
    exact Real.logb_le_logb_of_le (by exact_mod_cast (Finite.one_lt_card (α := K i)))
      (by exact_mod_cast Nat.pos_of_ne_zero (Subgroup.index_ne_zero_of_finite (H := P)))
      (by exact_mod_cast le)
  obtain ⟨s,g,t,c⟩ := global_shape K N P b nonneg large a
  have l (i : I) : s i ≤ Fintype.card (N i) := by
    have u : (s i : ℝ) ≤ Fintype.card (N i) := by linarith [t i,nonneg i,large i]
    exact_mod_cast u
  have h (i : I) := minimizes K N S ys x i (gen i) (full i) (l i) (g i)
  refine ⟨fun i => (h i).1,fun i => le_trans (Nat.cast_le.mpr (h i).2.2) (t i),
    (shape_mono K N (fun i => (h i).2.2)).trans (c.trans_eq (congrArg (· ^672) eq)),?_⟩
  exact together x fun i => (h i).2.1

end QIso.SmallIndex
