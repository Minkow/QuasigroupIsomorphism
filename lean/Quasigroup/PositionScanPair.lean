import Quasigroup.PositionScanTotal
import Quasigroup.PositionScanReturn

/-! Attach the observed charges to the proof-carrying answer for the actual route. The high-rank calculation only runs once per representative. -/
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

def one (g : G) :=
  let F := branchAt sz base pos A.toReady T g
  let v := (VectorChain.size sz base pos A.toReady T g).trans small
  compute A (build sz base A) F.route.last F.route.fixed F.order q v (s g) U m

theorem first (g : G) :
    (one sz base pos A T q small s g).1 =
      (terminals sz base pos A T q small s g).val := by
  let F := branchAt sz base pos A.toReady T g
  exact obs A (build sz base A) F.route.last F.route.fixed F.order sz base q
    ((VectorChain.size sz base pos A.toReady T g).trans small) (s g)

def input (g : G) : (branchAt sz base pos A.toReady T g).last.board.Answer × ℕ :=
  let y := one sz base pos A T q small s g
  (⟨y.1,by
    change (Schreier.reply (one sz base pos A T q small s g).1).Correct _
    rw [first]
    exact (terminals sz base pos A T q small s g).property⟩, y.2)

theorem same (g : G) :
    (input sz base pos A T q small s g).1 = terminals sz base pos A T q small s g :=
  Subtype.ext (first sz base pos A T q small s g)

theorem ceiling {c : ℕ} (size : Factors.PrimitiveSize.{u}) (law : PrimeCuts.PrimitiveInput.{u} c)
    (g : G) : (input sz base pos A T q small s g).2 ≤ tariff d c h := by
  let F := branchAt sz base pos A.toReady T g
  exact amount A (build sz base A) F.route.last F.route.fixed F.order sz base q
    ((VectorChain.size sz base pos A.toReady T g).trans small) (s g) size law

end QIso.PositionScan

