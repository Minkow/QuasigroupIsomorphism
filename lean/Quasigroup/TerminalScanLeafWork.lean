import Quasigroup.TerminalScanLeaf

/-! Charge the exact run whose state is passed to the reverse traversal. This bounds the number of orbit leaves. Their individual lists of right-side tasks still have to be charged. -/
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

theorem exposed :
    (leaf sz base a L W fix O).val = (tree a L W fix O U m).state := rfl

include sz base in
theorem tasks {c : ℕ} (size : Factors.PrimitiveSize.{u}) (law : PrimeCuts.PrimitiveInput.{u} c) :
    let t := tree a L W fix O U m
    t.nodes ≤ W.degree^(Factors.Common.exponent c+2) ∧
    t.leaves ≤ W.degree^(Factors.Common.exponent c+1) := by
  letI := solvent Z.cut.J b
  exact L.property.work fix O (all_keys a.split.2.2.1)
    (Sims.decides sz (cutBase base Z.cut.J)) _ (valid sz base a L W fix O) size law

theorem compressed [Finite G] {g : Z.cut.J} {T : List Z.cut.J}
    (e : (leaf sz base a L W fix O).val = some (g,T)) :
    2^T.length ≤ Nat.card Z.cut.J :=
  L.property.tiny fix O (all_keys a.split.2.2.1)
    (Sims.decides sz (cutBase base Z.cut.J)) (refMethods (U := U) (n := n) (m := m) L W fix O) e

end QIso.TerminalScan

