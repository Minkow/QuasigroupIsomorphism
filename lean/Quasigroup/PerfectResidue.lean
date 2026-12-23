import Quasigroup.LastDerived
import Quasigroup.ShortList

/-! A single stable derived subgroup can replace a product of
individually lifted factors. The factors need only be available
in the structural proof of the length and prime bounds. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Separation
open Subgroup
universe u v w
variable {G : Type u} [Group G] {H K L T : Subgroup G}

def Perfect (H : Subgroup G) := ⁅H,H⁆ = H

namespace Perfect
variable (h : Perfect H)
include h

theorem stays (i : ℕ) : derived H i = H := by
  induction i with
  | zero => rfl
  | succ i ih => rw [derived,ih]; exact h

theorem contained (le : H ≤ K) (i : ℕ) : H ≤ derived K i :=
  (h.stays i).symm.le.trans (derived_mono le i)

theorem image {C : Type v} [Group C] (π : G →* C) : Perfect (H.map π) := by
  rw [Perfect,←map_commutator,h]

theorem dies [IsSolvable G] : H = ⊥ := by
  by_contra nz
  exact (IsSolvable.commutator_lt_of_ne_bot nz).ne h

end Perfect

theorem stable [Finite G] (H : Subgroup G) {b : ℕ} (room : Nat.card H < 2^(b+1)) :
    Perfect (derived H b) := by
  induction b generalizing H with
  | zero =>
    by_contra h
    have a := Short.doubles (lt_of_le_of_ne (commutator_le_self H) h)
    have s : 0 < Nat.card (⁅H,H⁆ : Subgroup G) := Nat.card_pos
    omega
  | succ b ih =>
    by_cases h : Perfect H
    · rw [h.stays]; exact h
    have a := Short.doubles (lt_of_le_of_ne (commutator_le_self H) h)
    rw [shift]
    apply ih
    rw [pow_succ' _ (b+1)] at room
    omega

variable {C : Type v} [Group C] (π : G →* C)

theorem projection (H : Subgroup G) (b : ℕ) :
    (derived H b).map π = derived (H.map π) b := by
  induction b with
  | zero => rfl
  | succ b ih => rw [derived,map_commutator,ih]; rfl

theorem residue_full (sur : Function.Surjective π) (h : Perfect (⊤ : Subgroup C)) (b : ℕ) :
    (derived (⊤ : Subgroup G) b).map π = ⊤ := by
  rw [projection,Subgroup.map_top_of_surjective _ sur,h.stays]

theorem under [H.Normal] (sol : IsSolvable (G ⧸ H)) (h : Perfect K) : K ≤ H :=
  (vanishes _ _).mpr (h.image (QuotientGroup.mk' H)).dies

theorem residue_le [H.Normal] [Finite G] [IsSolvable π.ker] (sur : H.map π = ⊤)
    {b : ℕ} (room : Nat.card G < 2^(b+1)) : derived (⊤ : Subgroup G) b ≤ H :=
  under (soluble π H sur) (stable ⊤ ((Nat.card_le_card_of_injective _
    Subtype.val_injective).trans_lt room))

end QIso.Separation
