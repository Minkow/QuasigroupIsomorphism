import Quasigroup.KnownBoardCut

/-! Use a single subgroup and one list of generators for all representatives, shifting only the target coloring. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.KnownBoard
open Carry Wiring Equiv Short Schreier
universe u v w t
variable {α : Type u} {G : Type u} [Group G] {l : List Axis.{u}}
    {d z n c : ℕ}
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 14800
set_option synthInstance.maxHeartbeats 290000
open Factors Clifford PrimeCuts Tensor.Problem Shifts
variable {ε : ℝ}
variable [Finite G] (D : Cover G (space l).T) (law : Laws.{u} c)
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 320000
set_option synthInstance.maxSize 16800
open Isolation
variable [MulAction G α] [Finite α] (V : List α) (ok : Sims.Base (⊤ : Subgroup G) V)
    {S : List D.joint} (gen : groupOf S = ⊤)
    (win : Window n c ε) (count : Nat.card α ≤ n)
    (room : Carry.volume l ≤ 2 * Real.logb 2 n)
    (size : bits D.joint ≤ 5*(Real.logb 2 n)^2 + Real.logb 2 n)
    (W : Board D.joint) (bs : W.degree ≤ (n+n^2)^2)
set_option maxHeartbeats 4700000

def branch (r : D.joint) : Result (restrictBoard (subgroup D law) W r) n c ε := by
  letI := action D α
  let J := subgroup D law
  let a := tour D law V ok S gen
  have u : PrimeCuts.volume (inside D J) ≤ 2^(2*costLog n) :=
    (inside_volume D J).le.trans (tuples win.big room)
  exact compare win law (inside D J) a.keys a.all (base l V) _ u
    (inside_separate D J) (old D law) (tiny D J win.big size)
    (VectorChain.cutBase (based D V ok) J)
    (degree win.big count room) (bs.trans (positions win.big))

def resolve : W.Answer :=
  Isolation.answer W (fun r => (branch D law V ok gen win count room size W bs r).answer)
    (tour D law V ok S gen) (yes D V ok)

def spent : ℕ :=
  let q := tour D law V ok S gen
  1 + (q.reps.map fun r => 1 + (branch D law V ok gen win count room size W bs r).weight).sum

theorem short_output {x : D.joint} {L : List D.joint}
    (output : (resolve D law V ok gen win count room size W bs).val = some (x,L)) :
    L.length ≤ 6*costLog n^2 :=
  Isolation.output_length W _ (tour D law V ok S gen) (yes D V ok)
    (group_order D win.big size) output

end QIso.KnownBoard

