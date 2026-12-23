import Quasigroup.PositionScanPair

/-! The terminal result is passed directly to the measured return on the same frame. A rejected terminal carries no additional digit charges. -/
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

def branch (g : G) : State G × ℕ :=
  let y := input sz base pos A T q small s g
  let P := LiftMeter.plan sz base pos A.toReady T mass pol g
  let z := P.reverse y.1
  let w := Soluble.shrink (Isolation.subtest (Sims.member U m) Z.cut.J) z.answer.val
  (Records.shift g (Sims.push Z.cut.J.subtype w), y.2+z.calls)

theorem row (g : G) :
    let l := LiftMeter.row sz base pos A.toReady T mass pol (terminals sz base pos A T q small s) g
    branch sz base pos A T q small s mass pol g =
      (l.1,(input sz base pos A T q small s g).2+l.2) := by
  unfold branch
  dsimp only
  rw [same]
  rfl

theorem rejected (g : G) (e : (one sz base pos A T q small s g).1 = none) :
    branch sz base pos A T q small s mass pol g =
      (none,(input sz base pos A T q small s g).2) := by
  rw [first] at e
  have h := LiftMeter.halt sz base pos A.toReady T mass pol (terminals sz base pos A T q small s) g e
  rw [row]
  unfold LiftMeter.row
  dsimp only
  rw [h.1,h.2,Nat.add_zero]
  rfl

theorem branch_cost {c : ℕ} (size : Factors.PrimitiveSize.{u}) (law : PrimeCuts.PrimitiveInput.{u} c)
    (g : G) : (branch sz base pos A T q small s mass pol g).2 ≤
      tariff d c h + Nat.log 2 (Nat.card (VectorChain.kernel Z b)) := by
  rw [row]
  exact Nat.add_le_add (ceiling sz base pos A T q small s size law g)
    (LiftMeter.local_bound sz base pos A.toReady T mass pol (terminals sz base pos A T q small s) g)

end QIso.PositionScan

