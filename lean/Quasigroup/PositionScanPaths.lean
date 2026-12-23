import Quasigroup.PositionScanRun

/-! One representation and one lifting table suffice for every terminal task. Only the support computation itself is specialized to a particular last board. -/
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

abbrev Tasks : Type u := ∀ g : G,
  let F := branchAt sz base pos A.toReady T g
  Supply (build sz base A) F.route.last F.route.fixed q
    ((VectorChain.size sz base pos A.toReady T g).trans small)

def sample : Tasks sz base pos A T q small := fun g =>
  let F := branchAt sz base pos A.toReady T g
  fallback (build sz base A) F.route.last F.route.fixed q
    ((VectorChain.size sz base pos A.toReady T g).trans small)

def terminals (s : Tasks sz base pos A T q small) :
    LiftMeter.Terminals sz base pos A.toReady T := fun g =>
  let F := branchAt sz base pos A.toReady T g
  result A (build sz base A) F.route.last F.route.fixed F.order sz base q
    ((VectorChain.size sz base pos A.toReady T g).trans small) (s g)

end QIso.PositionScan

