import Quasigroup.PrimaryProduct
import Mathlib.Data.Set.Card.Arithmetic

/-! The product costs the sum of the returned generator counts. No Cartesian product of generator sets is formed. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Primary
open Finset Glue
universe u v w
variable {n p m : ℕ} {X : Type u} [AddCommGroup X] {Y : Type v} [AddCommGroup Y]
namespace Product
variable {I : Type u} [Fintype I] {G : I → Type v} [∀ i, Group (G i)]

variable [∀ i, Finite (G i)] (R : ∀ i, Reply (G i))

theorem count : (collect R).number ≤ ∑ i, (R i).number := by
  unfold collect
  split
  · exact Nat.zero_le _
  change (lift _).ncard ≤ _
  unfold lift
  apply (Set.ncard_iUnion_le_of_fintype _).trans
  apply sum_le_sum
  intro i _
  apply (Set.ncard_image_le (Set.toFinite _)).trans
  change (gens (R i)).ncard ≤ _
  cases R i with
  | no => simp [gens,Reply.number]
  | yes => exact le_rfl

end Product

end QIso.Primary

