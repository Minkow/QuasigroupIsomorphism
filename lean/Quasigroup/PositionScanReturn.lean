import Quasigroup.PositionScanPaths

/-! The mask search and the reverse digit solvers meet at exactly the same terminal coset. Their budgets can therefore be added. -/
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

def outcome :=
  LiftMeter.outcome sz base pos A.toReady T mass pol (terminals sz base pos A T q small s)

theorem identity :
    let o := outcome sz base pos A T q small s mass pol
    (Schreier.reply o.1).Correct T.board.Match ∧ (∀ g L, o.1 = some (g,L) → L.length ≤ b) ∧
    o.2 ≤ r*b :=
  LiftMeter.summary sz base pos A.toReady T mass pol (terminals sz base pos A T q small s)

theorem partial_sum :
    (outcome sz base pos A T q small s mass pol).2 ≤
      Z.cut.lists.1.length * Nat.log 2 (Nat.card (VectorChain.kernel Z b)) :=
  LiftMeter.digits sz base pos A.toReady T mass pol (terminals sz base pos A T q small s)

end QIso.PositionScan

