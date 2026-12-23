import Quasigroup.TupleProduct
import Quasigroup.PositionTable

/-! The linear case of the reduction to complete tuple tables. Any
generator list may be used, including one for a proper subgroup.
One search in a supergroup suffices for all subsequent restrictions. -/
noncomputable section
set_option autoImplicit false
open scoped Classical Matrix
namespace QIso.SmallIndex
open Matrix (SpecialLinearGroup)
open BlockTest BlockTest.Standard
attribute [local instance] naturalAction contra
universe u v w t r
variable {I : Type t} [Fintype I]
variable (K : I → Type u) [∀ i, Field (K i)] [∀ i, Finite (K i)]
  (N : I → Type v) [∀ i, Fintype (N i)] [∀ i, DecidableEq (N i)] (b : I → ℝ)

open Position Short Glue
variable {X : Type w} [Finite X] [MulAction (ProductGroup K N) X]
  (nonneg : ∀ i, 0 ≤ b i) (large : ∀ i, 200*(1+b i) ≤ Fintype.card (N i))
  (idx : ∀ i, Real.logb (Nat.card (K i)) (Nat.card X) ≤ b i*Fintype.card (N i))
  (S : List (ProductGroup K N)) (ys : List (Deck K N b))
  (full : ∀ y, y ∈ ys)

include nonneg large idx full

theorem all_points (x : X) : ∃ y ∈ ys, Supports S x y := by
  obtain ⟨y,h⟩ := product_support K N b x nonneg large idx
  exact ⟨y,full y,fun g _ => h g⟩

variable [Fintype (Deck K N b)] [DecidableEq (Deck K N b)] [DecidableEq X]
  {C : Type r} (c d : X → C)

theorem linear_table {g : ProductGroup K N} (hg : g ∈ groupOf S) :
    (∀ v, table S ys c v = table S ys d (g • v)) ↔ ∀ x, c x = d (g • x) :=
  table_iff S ys (all_points K N b nonneg large idx S ys full) c d hg

theorem linear_restriction (P : ProductGroup K N → Prop)
    (inside : ∀ g, P g → g ∈ groupOf S) (w : Reply (ProductGroup K N)) :
    w.Correct (fun g => P g ∧ ∀ v, table S ys c v = table S ys d (g • v)) ↔
    w.Correct (fun g => P g ∧ ∀ x, c x = d (g • x)) :=
  reply_iff S ys (all_points K N b nonneg large idx S ys full) c d P inside w

end QIso.SmallIndex
