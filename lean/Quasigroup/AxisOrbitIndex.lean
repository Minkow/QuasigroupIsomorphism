import Quasigroup.ClassLevels
import Quasigroup.AxisRankCopies

/-! For a subgroup H, the orbit at level L maps to the orbit modulo R. The same comparison with centralizers needs just the inequality in the displayed direction. -/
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

def mid (H L R : Subgroup G) := R ⊔ (H ⊓ L)

variable [Finite G] (H : Subgroup G)

theorem positive (B : Subgroup G) : 0 < H.relIndex B := by
  rw [relIndex,index]
  exact Nat.card_pos

theorem divide [R.Normal] (step : R ≤ L) :
    H.relIndex R * (mid H L R).relIndex L = H.relIndex L := by
  have t : R.relIndex (mid H L R) = R.relIndex (H ⊓ L) := relIndex_sup_left _ _
  apply Nat.eq_of_mul_eq_mul_left (positive R (H ⊓ L))
  calc
    _ = H.relIndex R * (R.relIndex (mid H L R) * (mid H L R).relIndex L) := by rw [t];ring
    _ = (H ⊓ R).relIndex L := by
      rw [relIndex_mul_relIndex R (mid H L R) L le_sup_left (sup_le step inf_le_right),
        ←relIndex_inf_mul_relIndex H R L,inf_of_le_left step]
    _ = _ := by rw [inf_comm,relIndex_inf_mul_relIndex]

theorem central (C : Subgroup G) (step : R ≤ L) :
    H.relIndex (R ⊓ C) * (mid H L R).relIndex (L ⊓ C) ≤ H.relIndex (L ⊓ C) := by
  have below : R ⊓ C ≤ mid H L R ⊓ (L ⊓ C) :=
    le_inf (inf_le_left.trans le_sup_left) (inf_le_inf_right C step)
  have h : H ⊓ mid H L R ⊓ (L ⊓ C) = H ⊓ (L ⊓ C) := by
    apply le_antisymm (inf_le_inf_right _ inf_le_left)
    exact le_inf (le_inf inf_le_left
      (le_sup_of_le_right (le_inf inf_le_left (inf_le_right.trans inf_le_left)))) inf_le_right
  refine (Nat.mul_le_mul_right _ (relIndex_le_of_le_right below
    (H := H) (positive _ _).ne')).trans_eq ?_
  rw [relIndex_inf_mul_relIndex,←inf_relIndex_right _ (L ⊓ C),h,inf_relIndex_right]

end QIso.AxisOrbit

