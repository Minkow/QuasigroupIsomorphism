import Quasigroup.WideBoardSift

/-! The same coset tour supplies the representatives and the subgroup keys. Each board is compared on the restricted group and returned with its actual weight. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.WideBoard
open Carry Wiring Equiv Short Schreier Glue KnownBoard
open Factors Clifford PrimeCuts Tensor.Problem Shifts
universe u v w t
variable {G : Type u} [Group G] {α β : Type u} {l : List Axis.{u}} {n c : ℕ} {ε : ℝ}
set_option maxHeartbeats 4300000
set_option synthInstance.maxSize 18500
set_option synthInstance.maxHeartbeats 360000
variable [Finite G] (D : Cover G (space l).T) (law : Laws.{u} c)
    [MulAction G α] [Finite α] (V : List α) (ok : Sims.Base (⊤ : Subgroup G) V)
    {S : List D.joint} (gen : groupOf S = ⊤) (w : NameBoard.Ready n c ε)
    (count : Nat.card α ≤ n+n^2) (room : Carry.volume l ≤ 2*Real.logb 2 n)
    (size : bits D.joint ≤ 5*(Real.logb 2 n)^2 + Real.logb 2 n)
    (mass : xi D.matrices.ker ≤ KnownBoard.allowance n c ε)
    (len : V.length ≤ n+n^2) (few : S.length ≤ 6*costLog n^2)
set_option maxHeartbeats 5100000
open Isolation
variable (W : Board D.joint) (bs : W.degree ≤ NameBoard.limit n ε)
    (q : Tour (subgroup D law) (subgroup D law).index)

def branch (r : D.joint) : Result (restrictBoard (subgroup D law) W r) n c ε := by
  letI := KnownBoard.action D α
  let J := subgroup D law
  have u : PrimeCuts.volume (inside D J) ≤ 2^(2*costLog n) :=
    (inside_volume D J).le.trans (tuples w.core.big room)
  exact NameBoard.compare w law (inside D J) q.keys q.all (KnownBoard.base l V) _ u
    (inside_separate D J) (old D law) (tiny D J w.core.big size)
    (VectorChain.cutBase (based D V ok) J)
    ((domain w.core.big room count).trans wide) bs

def pieces (r : D.joint) : State D.joint × ℕ :=
  let z := branch D law V ok w count room size W bs q r
  let short := Soluble.shrink (Isolation.subtest (member D V) (subgroup D law)) z.receipt.answer
  (Records.shift r (Sims.push (subgroup D law).subtype short),1 + z.weight)

def answers := q.reps.map (pieces D law V ok w count room size W bs q)

theorem states : (answers D law V ok w count room size W bs q).map Prod.fst =
    Isolation.pack W (fun r => (branch D law V ok w count room size W bs q r).answer)
      q (yes D V ok) := by
  rw [answers,List.map_map]
  rfl

theorem amounts : (answers D law V ok w count room size W bs q).map Prod.snd =
    q.reps.map (fun r => 1 + (branch D law V ok w count room size W bs q r).weight) := by
  rw [answers,List.map_map]
  rfl

end QIso.WideBoard

