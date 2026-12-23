import Quasigroup.TerminalScanSoluble
import Quasigroup.DerivedHalt

/-! A simultaneous solubility test for permutation images. One generating list of the stable derived term suffices for every homomorphism with this source. -/
set_option autoImplicit false
namespace QIso.ResidualScan
open Short Subgroup Separation
universe u v w
variable {G : Type u} [Group G] {C : Type v} [Group C] (π : G →* C)
    {b : ℕ} {S T : List G} {member : G → List G → Bool}
    (ok : ∀ g L, member g L = true ↔ g ∈ groupOf L)
set_option maxHeartbeats 650000

theorem if_killed (le : finalPart G b ≤ π.ker) : IsSolvable π.range := by
  letI := TerminalScan.solvent G b
  have h : finalPart G b ≤ π.rangeRestrict.ker := by
    intro x m
    exact MonoidHom.mem_ker.mpr (Subtype.ext (MonoidHom.mem_ker.mp (le m)))
  let q := QuotientGroup.lift (finalPart G b) π.rangeRestrict h
  have sur : Function.Surjective q := by
    intro y
    obtain ⟨g,e⟩ := π.rangeRestrict_surjective y
    exact ⟨QuotientGroup.mk g,e⟩
  exact solvable_of_surjective sur

variable [Finite G] (mass : Nat.card G ≤ 2^b)
include mass
theorem criterion : IsSolvable π.range ↔ finalPart G b ≤ π.ker := by
  refine ⟨fun sol => ?_,if_killed π⟩
  have h := stable (⊤ : Subgroup G) ((Nat.card_le_card_of_injective _ Subtype.val_injective).trans_lt
    (mass.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self b))))
  have e := (Subgroup.map_eq_bot_iff _).mp (h.image π.rangeRestrict).dies
  exact fun x m => MonoidHom.mem_ker.mpr (congrArg Subtype.val (MonoidHom.mem_ker.mp (e m)))

theorem by_list (gen : groupOf T = finalPart G b) :
    IsSolvable π.range ↔ ∀ t ∈ T, π t = 1 := by
  rw [criterion π mass,←gen]
  exact Subgroup.closure_le _

end QIso.ResidualScan

