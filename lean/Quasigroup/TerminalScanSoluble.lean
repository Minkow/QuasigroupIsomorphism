import Quasigroup.TerminalScanTerminal
import Quasigroup.ResidueControl

/-! The soluble factor is a quotient by a derived term. Its derived length is bounded even before stabilization. -/
set_option autoImplicit false
namespace QIso.TerminalScan
open Short Shifts VectorModel Separation
universe u v w
variable {G C : Type u} [Group G] [Group C] {D : Subgroup G} [D.Normal]
    {π : G →* C} {back : C → G} {T : List G} {B : Board G}
set_option maxHeartbeats 720000
set_option synthInstance.maxHeartbeats 150000

theorem solvent (G : Type u) [Group G] (b : ℕ) : IsSolvable (G ⧸ finalPart G b) := by
  have e (i : ℕ) : derivedSeries G i = derived (⊤ : Subgroup G) i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [derivedSeries_succ,derived,ih]
  refine ⟨⟨b,?_⟩⟩
  rw [← map_derivedSeries_eq (QuotientGroup.mk'_surjective (finalPart G b)) b,e,Subgroup.map_eq_bot_iff,QuotientGroup.ker_mk']

end QIso.TerminalScan

