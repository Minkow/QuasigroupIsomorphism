import Quasigroup.PositionScanReceipt

/-! Exact projection onto the earlier digit counter and separate estimates for the four remaining counters. The estimates use the actual length of the cut list. -/
noncomputable section
set_option autoImplicit false
namespace QIso.PositionScan
open TerminalScan Shifts Short VectorModel Separation FlagScan VectorChain
open Carry Wiring ExplicitPosition
universe u v
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 195000
set_option maxHeartbeats 1200000
variable {C R : Type u} [Group C] [Group R] {I : Type u} {X : I → Axis.{u}}
    {a h d : ℕ}

variable {G : Type u} [Group G] [Finite G] {Z : KernelScan.Output G} {n r b p m : ℕ}
    {Y : Type v} [MulAction G Y] [DecidableEq Y] [Finite Y] {U : List Y}
    (sz : Nat.card Y ≤ m) (base : Sims.Base (⊤ : Subgroup G) U) (pos : 0 < m)
    (A : Access Z b r p n) (T : Stage G)
    (q : Charts Z.cut.data.view.range h d a) (small : footprint G m p T.board.degree ≤ h)
variable (s : Tasks sz base pos A T q small) (mass : Nat.card G ≤ 2^b)
    (pol : Adic.Policy Z.cut.J b m (footprint G m p T.board.degree))

open Schreier Glue

theorem digits_eq :
    (details sz base pos A T q small s mass pol).digits =
      (outcome sz base pos A T q small s mass pol).2 := by
  simp only [details,outcome,LiftMeter.outcome,LiftMeter.rows,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro g _
  simp only [Function.comp_apply,ticket,LiftMeter.row,LiftMeter.traces]
  rw [same]

theorem account {c : ℕ} (size : Factors.PrimitiveSize.{u}) (law : PrimeCuts.PrimitiveInput.{u} c) :
    let o := details sz base pos A T q small s mass pol
    o.terminal ≤ Z.cut.lists.1.length * tariff d c h ∧
    o.digits ≤ Z.cut.lists.1.length * Nat.log 2 (Nat.card (VectorChain.kernel Z b)) := by
  dsimp only
  rw [digits_eq]
  refine ⟨?_,partial_sum sz base pos A T q small s mass pol⟩
  simp only [details,List.map_map]
  exact Soluble.sum_list _ _ _ (ceiling sz base pos A T q small s size law)

end QIso.PositionScan

