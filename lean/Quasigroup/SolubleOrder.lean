import Quasigroup.NineStep

/-! An unconditional order estimate for finite soluble irreducible
linear groups, including imprimitive representations in positive characteristic. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Soluble.Linear
open Subgroup Factors
universe u

theorem below (n : ℕ) : Below.{u} n := by
  induction n using Nat.strong_induction_on with
  | h k ih =>
    intro E _ _ _ lt p e H _ irr
    rcases isEmpty_or_nonempty (DirectBlocks H) with prim|blocks
    · exact primitive_step (ih _ lt) e irr prim
    obtain ⟨D⟩ := blocks
    exact permuted_step (ih _ lt) e irr D

theorem irreducible_order {E : Type u} [Group E] [Finite E] [Nontrivial E]
    {H : Subgroup (MulAut E)} [IsSolvable H] {p : ℕ}
    (e : Elementary E p) (irr : Irreducible H) :
    bits H ≤ 9*bits E - 4 :=
  below (Nat.card E + 1) E (Nat.lt_succ_self _) p e H irr

theorem price_nine (G : Type u) [Group G] [Finite G] [IsSolvable G] :
    Price G 9 := by
  apply (below (Nat.card G + 1)).price
  exact fun T _ => T.card_le_card_group.trans_lt (Nat.lt_succ_self _)

open Cross

theorem dichotomy {G : Type u} [Group G] [Finite G] [IsSolvable G]
    {M : Type*} [AddCommGroup M] [Finite M] [Nontrivial M]
    {ρ : Rep G M} {p a N : ℕ}
    (faith : Function.Injective ρ) (size : Small M p a) (cycle : Powers ρ N) :
    Breaks ρ ∨ Nat.card G ≤ (a*a)^10*N := by
  apply split_or_bounded (β := 9) faith size cycle
  intro Z mx
  letI := mx.normal
  exact price_nine _

end QIso.Soluble.Linear
