import Quasigroup.AdaptiveLinear
import Quasigroup.CoupledRows

/-! A single family of selected tuple domains works for every
subgroup produced by the coupled orbit recursion. The cell bound
covers even the entries outside the currently used orbit. -/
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
universe s l
open Glue Schreier Coupled
variable {G : Type l} [Group G] {F : Type s} [Group F] {A : Type r}
    {X : Type w} [MulAction G X] [MulAction F X] [MulAction (ProductGroup K N) X]
    [DecidableEq X] [Fintype X] [∀ i j, Fintype (Slot K N i j)]
    [∀ i j, DecidableEq (Slot K N i j)]
    (S : ∀ i, List (SpecialLinearGroup (N i) (K i))) (ys : ∀ i j, List (Slot K N i j))
    [∀ x : X, Fintype (Domain K N S ys x)] [∀ x : X, DecidableEq (Domain K N S ys x)]
    (b : I → ℝ) (gen : ∀ i, groupOf (S i) = ⊤) (full : ∀ i j y, y ∈ ys i j)
    (nonneg : ∀ i, 0 ≤ b i) (large : ∀ i, 200*(1+b i) ≤ Fintype.card (N i))
    (idx : ∀ i, Real.logb (Nat.card (K i)) (Nat.card X) ≤ b i*Fintype.card (N i))
include gen full nonneg large idx

set_option exponentiation.threshold 700 in
theorem coupled (d : Coupled.Data G F (ProductGroup K N) X)
    (raise : List G → Sims.Lifter G (ProductGroup K N))
    (lift : ∀ T, Sims.Exact (raise T) d.right T)
    (tables : Tables (ProductGroup K N) (Domain K N S ys (X := X)) A)
    (solve : TableCorrect tables) (member : G → List G → Bool)
    (ok : ∀ g T, member g T = true ↔ g ∈ groupOf T)
    (L : List X) (all : ∀ x, x ∈ L) (u : G) (T : List G) (c e : X → A) :
    let witness := selected K N S ys (X := X)
    let m := usingRows raise witness tables
    let out := d.run m u T c e member L
    (reply out.state).Correct (fun g => g ∈ coset u (groupOf T) ∧ ∀ y, c y = e (g • y)) ∧
    (∑ x : X, Nat.card (Domain K N S ys x)) ≤ Nat.card X ^ 673 := by
  refine ⟨Coupled.reduction raise (selected K N S ys (X := X)) tables d member ok
    L all lift ?_ solve u T c e,table_cells K N S ys b gen full nonneg large idx⟩
  intro _ x g _
  exact combined K N S ys x b gen full nonneg large idx g

end QIso.SmallIndex
