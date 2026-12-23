import Quasigroup.SliceLiftMenu

/-! Count labels before collisions. The number of unmatched rows enters only linearly. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.SliceLift
open Separation Planes.PlanarSL Cross
universe u
variable {ι : Type u} {W : ι → Type u} [∀ i, Group (W i)] {pn : ι → ℕ}
    {a b p : ℕ} [Fact p.Prime] (D : ∀ i, InnerLayer.Test (W i) (pn i) a b)
    (large : 256*(b+1)^3 < a) (idx : Fin 3 → ι)
attribute [local instance] InnerLayer.Test.field InnerLayer.Test.char
set_option maxHeartbeats 940000

open Separation.Cover Subgroup
variable {G : Type u} [Group G] {C : ι → Type u} [∀ i, Group (C i)]
    {π : G →* ∀ i, C i} {z : ∀ i, W i →* C i}
    (d : Atlas π z pn a b)
variable [Finite G] [Fintype ι] [∀ i, Finite (W i)] [IsSolvable π.ker]

variable {D large d} (U : Menu D large d p)
omit [Fact p.Prime] in
theorem count : Nat.card (Label pn p) = (Nat.card (Match pn p))^3 + Nat.card (Rest pn p) := by
  rw [Label,Nat.card_sum,Nat.card_fun,Nat.card_eq_fintype_card (α := Fin 3),Fintype.card_fin]

omit [Fact p.Prime] in
theorem count_le : Nat.card (Label pn p) ≤ (Fintype.card ι)^3 + Fintype.card ι := by
  rw [count,←Nat.card_eq_fintype_card]
  exact Nat.add_le_add
    (Nat.pow_le_pow_left (Nat.card_le_card_of_injective _ Subtype.val_injective) 3)
    (Nat.card_le_card_of_injective _ Subtype.val_injective)

omit [Finite G] [∀ i, Finite (W i)] [IsSolvable π.ker] in
theorem test_size : Nat.card U.tests ≤ (Fintype.card ι)^3 + Fintype.card ι :=
  (Nat.card_le_card_of_surjective (Set.rangeFactorization U.test) Set.rangeFactorization_surjective).trans count_le

end QIso.SliceLift

