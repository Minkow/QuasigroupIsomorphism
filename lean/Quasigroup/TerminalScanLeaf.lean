import Quasigroup.TerminalScanAccess

/-! On an explicit board fixed by the removed group, run the terminal two-factor routine. A separate projection exposes the exact recursion tree. -/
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

variable (a : Access Z b r p n) (L : TableFor Z b) (W : Board Z.cut.J)
    (fix : W.Fixed (kernel Z b)) (O : Deck W.X)

def refMethods (U : List Y) (n m : ℕ) : Coupled.Methods Z.cut.J Z.cut.data.view.range W.X ℕ := by
  letI := Z.cut.data.dec
  letI := O.dec
  letI := L.property.right fix
  exact Coupled.direct Z.cut.data.view.rangeRestrict Z.cut.data.points U n m O.entries

include sz base a in
theorem valid : L.property.Ready fix (refMethods (U := U) (n := n) (m := m) L W fix O) := by
  letI := Z.cut.data.dec
  letI := O.dec
  letI := L.property.right fix
  exact Coupled.reference Z.cut.data.view.rangeRestrict Z.cut.data.points U n m a.small sz
    (rangeBase Z.cut.data) (cutBase base Z.cut.J) O.all

def leaf : W.Answer :=
  L.property.answer fix O (all_keys a.split.2.2.1)
    (Sims.decides sz (cutBase base Z.cut.J)) _ (valid sz base a L W fix O)

def tree (U : List Y) (m : ℕ) :=
  L.property.run fix O (all_keys a.split.2.2.1) (refMethods (U := U) (n := n) (m := m) L W fix O)
    (member := Sims.member U m)

end QIso.TerminalScan

