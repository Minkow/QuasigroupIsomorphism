import Quasigroup.PositionScanBatch

/-! Separate the four terminal counters from the number of digit calls in a single execution. A uniform per-digit allowance can then be applied without multiplying the terminal costs. -/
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

structure Receipt (G : Type u) where
  answer : State G
  terminal : ℕ
  digits : ℕ

def Receipt.pair (x : Receipt G) : State G × ℕ := (x.answer,x.terminal+x.digits)

def ticket (g : G) : Receipt G :=
  let y := input sz base pos A T q small s g
  let P := LiftMeter.plan sz base pos A.toReady T mass pol g
  let z := P.reverse y.1
  let w := Soluble.shrink (Isolation.subtest (Sims.member U m) Z.cut.J) z.answer.val
  ⟨Records.shift g (Sims.push Z.cut.J.subtype w), y.2,z.calls⟩

def details : Receipt G :=
  let X := Z.cut.lists.1.map (ticket sz base pos A T q small s mass pol)
  ⟨Soluble.shrink (Sims.member U m) (Records.join (X.map Receipt.answer)),
    (X.map Receipt.terminal).sum,(X.map Receipt.digits).sum⟩

omit [Group G] [Finite G] [Finite Y] [DecidableEq Y] [MulAction G Y] in
theorem sums (X : List G) (f g : G → ℕ) :
    (X.map f).sum+(X.map g).sum = (X.map fun x => f x+g x).sum := by
  induction X with
  | nil => rfl
  | cons a X ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [←ih]
    omega

theorem collapse : (details sz base pos A T q small s mass pol).pair =
    runAll sz base pos A T q small s mass pol := by
  simp only [Receipt.pair,details,runAll,List.map_map]
  rw [sums]
  rfl

end QIso.PositionScan

