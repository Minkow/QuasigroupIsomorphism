import Quasigroup.PrimeCap
import Quasigroup.SiftBuild
import Mathlib.GroupTheory.GroupAction.Period

/-! The period of each base point divides the order of the
subgroup acting on it. Bound that period by the original degree,
then use the same exponent on every smaller normal section. -/
set_option autoImplicit false
namespace QIso.Separation
open Finset
universe u v
variable {d : ℕ} {P : Finset ℕ}

variable {G : Type u} [Group G] [Finite G] {X : Type v} [MulAction G X] [Finite X]
    {T : Subgroup G} {V : List X}

theorem base_power (base : Sims.Base (⊤ : Subgroup G) V)
    (size : Nat.card X ≤ d) (support : (Nat.card T).primeFactors ⊆ P)
    (g : G) (m : g ∈ T) :
    g^common P d = 1 := by
  apply base _ (Subgroup.mem_top _)
  intro x _
  let y : T := ⟨g,m⟩
  have q := (MulAction.period_dvd_orderOf y x).trans (orderOf_dvd_natCard y)
  have pos : 0 < Nat.card T := Nat.card_pos
  have small : MulAction.period y x ≤ d := by
    letI := Fintype.ofFinite X
    rw [MulAction.period_eq_minimalPeriod]
    rw [Nat.card_eq_fintype_card] at size
    exact Function.minimalPeriod_le_card.trans size
  have w := Cap.period (Nat.pos_of_dvd_of_pos q pos).ne' small
    ((Nat.primeFactors_mono q pos.ne').trans support)
  have eq := MulAction.pow_smul_eq_iff_period_dvd.mpr w
  change (y^common P d).val • x = x at eq
  rw [Subgroup.coe_pow] at eq
  exact eq

end QIso.Separation
