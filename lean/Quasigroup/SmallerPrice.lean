import Quasigroup.NineBudget
import Quasigroup.ChiefSmall

/-! Prove the price needed in the primitive case from smaller
modules only. The group being charged can be arbitrarily large. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Soluble.Linear
open Subgroup Factors
universe u

open Cross
variable {G Q : Type u} [Group G] [Group Q] {π : G →* Q}
    {M : Type u} [AddCommGroup M] [Finite M] [Nontrivial M] {ρ : Rep G M}
    {p a n : ℕ}

def Below (n : ℕ) : Prop :=
  ∀ (E : Type u) [Group E] [Finite E] [Nontrivial E], Nat.card E < n →
    ∀ p, Elementary E p → ∀ (H : Subgroup (MulAut E)) [IsSolvable H], Irreducible H →
      bits H ≤ 9*bits E - 4

theorem Below.price [Finite Q] [IsSolvable Q] (ih : Below.{u} n)
    (bound : ∀ T : Subgroup Q, Socle.Atom T → Nat.card T < n) :
    Price Q 9 := by
  intro A h
  obtain ⟨l,el⟩ := atomElementary h
  letI := h.normal
  haveI : Nontrivial A := (nontrivial_iff_ne_bot _).mpr h.nonzero
  haveI : IsSolvable (conjugate A).range :=
    solvable_of_surjective (conjugate A).rangeRestrict_surjective
  have c : Chief A := ⟨h.nonzero,h.minimal⟩
  exact from_bits (ih _ (bound _ h) l el _ c.irreducible)

theorem Below.unsplit [Finite G] [IsSolvable G] (ih : Below.{u} n)
    (faith : Function.Injective ρ) (unsplit : ¬ Breaks ρ)
    (size : Small M p a) (card : Nat.card M = n) (less : a*a < n) :
    Nat.card G ≤ (a*a)^(9+1)*n := by
  obtain ⟨Z,mx⟩ := largest G
  letI := mx.normal
  have ab : ∀ x y : Z, x*y = y*x := fun x y =>
    Subtype.ext (mem_centralizer_iff.mp (mx.comm y.property) x.val x.property)
  have free := free_of_unsplit ab faith unsplit
  apply via_center mx free size (free.orbit_bound.trans_eq card)
  apply ih.price
  intro T atom
  exact lt_of_le_of_lt (small_chief (QuotientGroup.mk'_surjective Z)
    (by rw [QuotientGroup.ker_mk']; exact mx) (ρ := ρ)
    (by rw [QuotientGroup.ker_mk']; exact free) size atom) less

end QIso.Soluble.Linear
