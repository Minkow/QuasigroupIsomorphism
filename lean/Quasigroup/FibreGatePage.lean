import Quasigroup.FibreGateSolve
import Quasigroup.FibreGridReturn

/-! Construct the zeroth page for all prescribed endpoint images. A failed transporter stores the empty state, while a positive transporter incurs one row-family search. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreGate
open Short Schreier Glue Glue.Family Glue.Active Equiv FibreNode FibreArchive
open FibreAction FibreLink FibrePass
universe u
set_option maxHeartbeats 3900000
set_option synthInstance.maxSize 20000
set_option synthInstance.maxHeartbeats 370000
open FibreRead FibreScale FibreMeter KnownBoard PrimeCuts Clifford
variable {α β δ O T : Type u} [Fintype α] [Group O] [Finite O] {P : Table α} {V : Family P}
    {n k c m : ℕ} {ε : ℝ} {C F : Call V 3 (fun _ => (k:ℝ)*m) O}
    {Q : Table β} {w : Follow.Ink δ} {u : α → δ} {v : β → δ} {e : α ≃ β}
    (U : Origin F Q w u v e n k) (p : Provider O n k c ε) (size : Fintype.card α ≤ n)
    (room : m ≤ costLog n) (t : Input C T n k) (A : Frame C (maximum n k))
    (q : FibreArchive.Path F C n k)
open FibreGrid
variable (D : SimpleBuild C.K) {X : Type u} [Fintype X]
    (M : Route (D.flat C.D) (FibreNode.nonab D) X)

def cell (i j : D.Index) (x y : X) :
    Evaluation (fun g : C.proj.range => M.Cell C.B 0 i j x y g.val)
      (profile p.w.toReady k) (inner n c ε) := by
  cases h : locate M.toTags t.keys i j x y with
  | none =>
    refine ⟨none,?_,0,by rw [Nat.cast_zero]; exact FibreMeter.nonneg _ _⟩
    intro g
    exact ⟨fun p => denied C.B M.toTags _ _ _ _ _ t.generate h g p,False.elim⟩
  | some r =>
    let S := keys M.toTags t.keys i j
    let z := solve U p size room A q S r
    let Y := (p.group size room A).A
    refine ⟨reduce Y z.state,?_,z.spent,z.paid⟩
    intro g
    exact (success C.B M.toTags _ _ _ _ _ t.generate h g).trans
      ((z.correct g).trans (Soluble.shrink_eq (member_iff Y (p.group size room A).based)
        _ _).symm)

def start :
    Page C.B M 0 (count D.Index X * price (profile p.w.toReady k) (inner n c ε)) := by
  let z := cell U p size room t A q D M
  let build : Build C.proj.range D.Index X (price (profile p.w.toReady k) (inner n c ε)) :=
    fun i j x y => ⟨(z i j x y).state,(z i j x y).spent,(z i j x y).paid⟩
  exact materialize build (fun i j x y => (z i j x y).correct)

end QIso.FibreGate

