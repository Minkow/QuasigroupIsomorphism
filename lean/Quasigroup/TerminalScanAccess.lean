import Quasigroup.TerminalScanLookup
import Quasigroup.TerminalScanSoluble
import Quasigroup.TerminalScanCounts
import Quasigroup.LiftMeterSummary

/-! The data retained by one cut. The proof that the residual generators surject is erased. The resulting table can be shared across representatives. -/
set_option autoImplicit false
namespace QIso.TerminalScan
open Short Shifts VectorModel Separation
universe u v w
variable {G C : Type u} [Group G] [Group C] {D : Subgroup G} [D.Normal]
    {π : G →* C} {back : C → G} {T : List G} {B : Board G}
set_option maxHeartbeats 720000
set_option synthInstance.maxHeartbeats 150000

open VectorChain FlagScan Subgroup Isolation
variable {Z : KernelScan.Output G} {b r p n m : ℕ}
    {Y : Type v} [MulAction G Y] [DecidableEq Y] [Finite Y] {U : List Y}
    (sz : Nat.card Y ≤ m) (base : Sims.Base (⊤ : Subgroup G) U) (pos : 0 < m)
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1500000

structure Access (Z : KernelScan.Output G) (b r p n : ℕ) : Prop extends Ready Z b r p where
  stable : groupOf Z.files.residual = finalPart Z.cut.J b
  full : (finalPart Z.cut.J b).map Z.cut.data.view.rangeRestrict = ⊤
  small : Nat.card Z.cut.data.X ≤ n

theorem haveAccess {J : Subgroup G} {Q : Finset ℕ} {t : ℕ}
    (c : Complete J J.index Z.cut.lists) (bound : J.index ≤ r)
    (a : KernelScan.Verified Z.cut Z.files b t Q) (len : 9^Z.files.rows.length ≤ p)
    (image : Nat.card Z.cut.data.X ≤ n) : Access Z b r p n := by
  obtain ⟨v⟩ := a.series
  exact ⟨prepared c bound a len,a.correct.stable,v.done.full,image⟩

abbrev TableFor (Z : KernelScan.Output G) (b : ℕ) :=
  {L : Sims.Lifter Z.cut.J Z.cut.data.view.range //
    Section (finalPart Z.cut.J b) Z.cut.data.view.rangeRestrict L.back}

def build (a : Access Z b r p n) : TableFor Z b :=
  prepare Z.cut.data a.small sz (cutBase base Z.cut.J) a.stable a.full

end QIso.TerminalScan

