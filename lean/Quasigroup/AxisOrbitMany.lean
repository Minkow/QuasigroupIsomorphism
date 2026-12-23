import Quasigroup.AxisOrbitHit

/-! Every centralizer coset gives a full stabilizer fibre of successful conjugators. The inverse on the chosen quotient representative turns left cosets into the required right cosets. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisOrbit
open Subgroup Separation
universe u v w
variable {G : Type u} [Group G] {H L R N : Subgroup G}
    {p q r : ℕ}
set_option maxHeartbeats 1050000
set_option synthInstance.maxSize 14500
set_option synthInstance.maxHeartbeats 165000

variable [Finite G] (H N : Subgroup G) {C : Subgroup G} (sub : C ≤ N)
    (a : N) (E : Set N)

include sub in
theorem many (law : ∀ x : H.subgroupOf N, ∀ y : C,
    x.val * (inclusion sub y)⁻¹ * a ∈ E) :
    Nat.card (H.subgroupOf N) * H.relIndex C ≤ Nat.card E := by
  let Q := C ⧸ H.subgroupOf C
  let f : H.subgroupOf N × Q → E := fun u => ⟨_,law u.1 u.2.out⟩
  change Nat.card (H.subgroupOf N) * Nat.card Q ≤ Nat.card E
  rw [←Nat.card_prod]
  apply Nat.card_le_card_of_injective f
  rintro ⟨x,y⟩ ⟨x',y'⟩ e
  have h : x.val.val * y.out.val⁻¹ = x'.val.val * y'.out.val⁻¹ :=
    congrArg Subtype.val (mul_right_cancel (congrArg Subtype.val e :
      x.val * (inclusion sub y.out)⁻¹ * a = x'.val * (inclusion sub y'.out)⁻¹ * a))
  have b : y = y' := by
    have u : y.out.val⁻¹ * y'.out.val = x.val.val⁻¹ * x'.val.val := by
      apply (mul_left_cancel (a := x.val.val))
      rw [←mul_assoc,h,inv_mul_cancel_right,mul_inv_cancel_left]
    have c : y.out⁻¹ * y'.out ∈ H.subgroupOf C := by
      change y.out.val⁻¹*y'.out.val ∈ H
      rw [u]
      exact H.mul_mem (H.inv_mem x.property) x'.property
    exact (Quotient.out_eq y).symm.trans ((QuotientGroup.eq.mpr c).trans (Quotient.out_eq y'))
  subst y'
  have t : x = x' := Subtype.ext (Subtype.ext (mul_right_cancel h))
  rw [t]

end QIso.AxisOrbit

