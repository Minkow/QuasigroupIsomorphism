import Quasigroup.TerminalScanLeaf

/-! Build the lifting table once and form each route once. The executable path keeps the reference translation solvers. -/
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

variable [Finite G] (a : Access Z b r p n) (A : Stage G)

def stop (L : TableFor Z b) : LiftMeter.Terminals sz base pos a.toReady A := fun g =>
  let F := branchAt sz base pos a.toReady A g
  leaf sz base a L F.route.last F.route.fixed F.order

def path (L : TableFor Z b) (g : G) : (atRep A Z.cut.J g).board.Answer :=
  let F := branchAt sz base pos a.toReady A g
  let out := leaf sz base a L F.route.last F.route.fixed F.order
  F.apply F.route.slow out

def finish : A.board.Answer :=
  let L := build sz base a
  merge sz base a.split A (path sz base pos a A L)

theorem result (size : Nat.card G ≤ 2^b) :
    let t := (finish sz base pos a A).val
    (Schreier.reply t).Correct A.board.Match ∧
      ∀ g T, t = some (g,T) → T.length ≤ b :=
  ⟨(finish sz base pos a A).property,fun _ _ h => output sz base a.split A _ size h⟩

end QIso.TerminalScan

