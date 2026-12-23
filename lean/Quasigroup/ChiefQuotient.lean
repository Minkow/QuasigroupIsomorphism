import Quasigroup.ChiefAction
import Quasigroup.CentralSylow

/-! Induction on the group order keeps both the soluble-kernel
assumption and the size bound required by the cross-characteristic test. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Separation
open Subgroup
universe u v w
variable {G : Type u} [Group G] {H K L T : Subgroup G}

namespace Extension
variable {W : Type u} [Group W] {D : Type u} [Group D]
    {π : G →* W} {η : W →* D} {x y : G}
variable {p : ℕ} [Fact p.Prime]

variable [Finite G] [H.Normal] (le : H ≤ π.ker)

omit [Fact p.Prime] [H.Normal] in
theorem quotient_smaller (e : H ≠ ⊥) : Nat.card (G ⧸ H) < Nat.card G := by
  haveI := H.nontrivial_iff_ne_bot.mpr e
  rw [H.card_eq_card_quotient_mul_card_subgroup]
  simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left (Finite.one_lt_card (α := H))
    (Nat.card_pos (α := G ⧸ H))

omit [Fact p.Prime] [Finite G] in
theorem lift_solvable [IsSolvable π.ker] : IsSolvable (QuotientGroup.lift H π le).ker := by
  rw [QuotientGroup.ker_lift]
  apply solvable_of_surjective (f := (QuotientGroup.mk' H).subgroupMap π.ker)
  rintro ⟨_,x,m,rfl⟩
  exact ⟨⟨x,m⟩,rfl⟩

omit [Fact p.Prime] in
theorem lift_size : Nat.card (QuotientGroup.lift H π le).ker ≤ Nat.card π.ker := by
  rw [QuotientGroup.ker_lift]
  apply Nat.card_le_card_of_surjective ((QuotientGroup.mk' H).subgroupMap π.ker)
  rintro ⟨_,x,m,rfl⟩
  exact ⟨⟨x,m⟩,rfl⟩

omit [Fact p.Prime] [Finite G] in
theorem prime_lift (pg : IsPGroup p (QuotientGroup.lift H π le).ker)
    (elem : Socle.Elementary p H) (ne : p ≠ 0) : IsPGroup p π.ker := by
  rw [QuotientGroup.ker_lift] at pg
  have a : IsPGroup p (QuotientGroup.mk' H).ker := by
    rw [QuotientGroup.ker_mk']
    exact fun x => ⟨1,by rw [pow_one]; exact Subtype.ext ((elem ne).2 _ x.property)⟩
  have h := pg.comap_of_ker_isPGroup (QuotientGroup.mk' H) a
  rwa [Subgroup.comap_map_eq,QuotientGroup.ker_mk',sup_eq_left.mpr le] at h

variable {a : ℕ} (test : NoSmall W p a)
include test

theorem step [IsSolvable π.ker] (spans : π.ker ≤ ⁅(⊤ : Subgroup G),π.ker⁆)
    (pf : Perfect (⊤ : Subgroup G))
    (sur : Function.Surjective π) (size : Nat.card π.ker ≤ 2^a) (atom : Socle.Atom H)
    (pg : IsPGroup p (QuotientGroup.lift H π le).ker) : IsPGroup p π.ker := by
  haveI : IsSolvable H := solvable_of_solvable_injective (f := inclusion le)
    (fun _ _ e => Subtype.ext (congrArg (fun v : π.ker => v.val) e))
  obtain ⟨l,prime,elem⟩ := atom.prime
  by_cases e : l = p
  · subst l; exact prime_lift le pg elem prime.ne_zero
  have c := test.on_chief pf _ (lifted_full sur le) pg ((lift_size le).trans size) prime e elem
    ((Nat.le_of_dvd Nat.card_pos (card_dvd_of_le le)).trans size)
  rw [QuotientGroup.ker_lift] at pg
  exact of_central _ pg (by rw [QuotientGroup.ker_mk']; exact c) spans

end Extension
end QIso.Separation
