import Quasigroup.SolubleSize

/-! A deliberately weak price gives a small centralizer. Every
minimal normal subgroup lies there, so the true price may use induction. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Soluble.Linear
open Subgroup Factors
universe u v w
variable {G : Type u} [Group G] {A B C J Z : Subgroup G}
    {β : ℕ}

variable {Q : Type v} [Group Q] {π : G →* Q} {R T : Subgroup Q}

open Cross
variable {M : Type w} [AddCommGroup M] [Finite M] [Nontrivial M]
    {ρ : Rep G M} {p a N : ℕ}

theorem loose_price (Q : Type v) [Group Q] [Finite Q] : Price Q (Nat.card Q) := by
  intro A h
  letI := h.normal
  letI : Nontrivial A := (nontrivial_iff_ne_bot _).mpr h.nonzero
  exact (Nat.card_le_card_of_surjective _ (conjugate A).rangeRestrict_surjective).trans
    ((Nat.lt_two_pow_self (n := Nat.card Q)).le.trans
      (Nat.pow_le_pow_left (Finite.one_lt_card (α := A)) _))

theorem in_cent (paid : Paid R β) (atom : Socle.Atom T) : T ≤ cent R := by
  by_cases h : T ≤ R
  · exact h.trans paid.comm
  intro t m
  exact mem_centralizer_iff.mpr fun x a =>
    (commute_of_normal_of_disjoint R T paid.normal atom.normal
      (atom.disjoint paid.normal h).symm x t a m).eq

theorem small_chief [Finite Q] [IsSolvable Q] (sur : Function.Surjective π)
    (mx : Largest π.ker) (free : FreeOn ρ π.ker) (size : Small M p a)
    (atom : Socle.Atom T) :
    Nat.card T ≤ a*a := by
  obtain ⟨R,paid,k⟩ := central_bound sur mx (loose_price Q) free size
  exact (Subgroup.card_le_of_le (in_cent paid atom)).trans k

theorem FreeOn.orbit_bound (h : FreeOn ρ Z) : Nat.card Z ≤ Nat.card M := by
  obtain ⟨x,nz⟩ := exists_ne (0 : M)
  exact Nat.card_le_card_of_injective (fun g : Z => act ρ g.val x)
    (fun _ _ eq => Classical.byContradiction fun ne => nz (h.equal ne eq))

end QIso.Soluble.Linear
