import Quasigroup.PositionScanEstimate

/-! Uniform statement in the order of the original table. The logical answer, rejection, generator count and measured work refer to one and the same run. -/
noncomputable section
set_option autoImplicit false
namespace QIso.PositionScan
open TerminalScan VectorChain VectorModel Short Shifts PrimeCuts
universe u v
variable {G : Type u} [Group G] [Finite G]
    {Y : Type v} [MulAction G Y] [DecidableEq Y] [Finite Y]
    {c d z L B H : ℕ} {Z : KernelScan.Output G} {U : List Y} {T : Stage G}
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 8192

open Clifford Schreier Glue
variable {n K C : ℕ} {ε : ℝ} (big : 2 ≤ n) (sm : ε < margin C)
    (setup : PrimeCuts.Uniform K C c L n ε)
    (i : Instance c (costLog n) (tableZ n ε) L B H Z U T)
    (size : Factors.PrimitiveSize.{u}) (law : PrimitiveInput.{u} c)

def Certified (T : Stage G) (n L B c : ℕ) (ε : ℝ) (o : State G × ℕ) : Prop :=
  (reply o.1).Correct T.board.Match ∧
  (o.1 = none ↔ ¬∃ g, T.board.Match g) ∧
  (∀ g M, o.1 = some (g,M) → M.length ≤ B*costLog n^2) ∧
  (o.2:ℝ) ≤ 2^(coefficient L c*(Real.logb 2 n)^((2:ℝ)-ε))

omit [Finite G] [Finite Y] [MulAction G Y] [DecidableEq Y] in
theorem rejected_iff {s : State G} {P : G → Prop} (ok : (reply s).Correct P) :
    s = none ↔ ¬∃ g, P g := by
  cases s with
  | none => exact iff_of_true rfl (Reply.rejected.mp ok)
  | some e => exact iff_of_false (by simp) (fun v => v ⟨e.1,Reply.contains ok⟩)

include big sm setup size law in
theorem certified (data : i.Data)
    (pol : Instance.Prime Z (costLog n) (tableZ n ε) L B H T) :
    Certified T n L B c ε (i.run data pol) := by
  have t := i.estimate data pol size law
  exact ⟨t.1,rejected_iff t.1,t.2.1,numeric big i.params.size sm setup t.2.2⟩

include big sm setup size law in
theorem reference :
    Certified T n L B c ε i.reference := by
  have t := i.reference_ok size law
  exact ⟨t.1,rejected_iff t.1,t.2.1,numeric big i.params.size sm setup t.2.2⟩

end QIso.PositionScan

