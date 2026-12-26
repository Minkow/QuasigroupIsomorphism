import Supplement.Threshold.Central
import Supplement.Threshold.OneCopy
import Supplement.Normalizer.Restriction

/-!
# The exponent at the first simple summand

If there is just one copy, no factor for the centralizer enters
the semilinear count. If there are at least two, forty powers
of the summand cost at most twenty of the original space.
-/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Supplement
open Module Subgroup Moving
universe v
open Diagonal Factors
namespace Threshold
open Implementer

theorem repeated {u m : ℕ} (h : u^2 ≤ m) (pos : 0 < m) : u^40 ≤ m^38 := by
  have k := Nat.pow_le_pow_left h 20
  rw [←pow_mul] at k
  exact k.trans (Nat.pow_le_pow_right pos (by decide : 20 ≤ 38))

theorem exponent {u t a : ℕ} (pos : 0 < u) (big : u^40 < a) (c : a ≤ u*u^t) : 40 ≤ t := by
  by_contra! e
  rw [←pow_succ'] at c
  exact big.not_ge (c.trans (Nat.pow_le_pow_right pos (by omega)))

variable {P V U D : Type v} [Group P] [AddCommGroup V] [AddCommGroup U] [Field D] [Module D U]
  {π : P →* AddAut V} {R : Subgroup P} [R.Normal] {ρ : R →* AddAut U}
variable [Finite P] [Finite V] [Finite U] [Finite D] [Nontrivial U]

theorem bounds (mono : Function.Injective π) (q : Quasi R)
    (central : Nat.card (centralizer (R : Set P)) ≤ Nat.card V^2)
    (big : Nat.card V^40 < Nat.card P)
    (ι : U →+ V) (inj : Function.Injective ι) (hit : ∀ g x, ι (ρ g x) = π g.val (ι x))
    (copies : Nat.card U = Nat.card V ∨ Nat.card U^2 ≤ Nat.card V)
    (lin : ∀ g (c : D) x, ρ g (c • x) = c • ρ g x) (d : Dense ρ D)
    (amb : Nat.card P ≤ Nat.card (Additive ρ) * Nat.card (centralizer (R : Set P))) :
    40 ≤ finrank D U ∧ Nat.card U^40 < Nat.card (MulAut (R ⧸ center R)) * Nat.card Dˣ := by
  have count := (separate d lin).trans (Nat.mul_le_mul_left _ (degree_bound ρ D))
  rcases copies with eq|two
  · let e := AddEquiv.ofBijective ι ((Nat.bijective_iff_injective_and_card ι).mpr ⟨inj,eq⟩)
    rw [←eq] at big
    exact ⟨exponent Nat.card_pos big ((bound mono e hit).trans count),
      big.trans_le ((ambient R q).trans (Nat.mul_le_mul_left _ (scalars mono e hit d)))⟩
  have l := repeated two Nat.card_pos
  have lo : Nat.card V^38 < Nat.card (Additive ρ) := by
    by_contra! k
    have t := amb.trans (Nat.mul_le_mul k central)
    rw [←pow_add] at t
    exact big.not_ge t
  exact ⟨exponent Nat.card_pos (l.trans_lt lo) count,
    (l.trans_lt (large R q central big le_rfl)).trans_le (Nat.le_mul_of_pos_right _ Nat.card_pos)⟩

end Threshold
end QIso.Supplement
