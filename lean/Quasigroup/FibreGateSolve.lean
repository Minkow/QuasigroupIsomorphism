import Quasigroup.FibreGateReturn
import Quasigroup.FibreReadBase

/-! All initial cells with a successful orbit search can reuse a single-row solver restricted to the image of the mark stabilizer. Its order and kernel bounds only decrease. -/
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

variable (S : List C.H) (r : C.H)

def support : Support (old S) n k where
  A := board A.A S
  based := based A.A S
  width := (p.group size room A).width
  bound := (p.group size room A).bound.mono _ (Image S).subtype_injective

include p size room in
theorem cap : (profile p.w.toReady k).Bounds (Image S) (V.Strip 3) (V.Strip 3) :=
  ⟨(Nat.card_le_card_of_injective _ (Image S).subtype_injective).trans
    ((Nat.card_le_card_of_injective _ C.proj.range.subtype_injective).trans
      (FibreLink.full p.w.toReady size room (p.p.order p.w.toReady) C)),
    FibreLink.positions p.w.toReady size V .base,FibreLink.positions p.w.toReady size V .base⟩

def job : Task (rows A.A S q.p r).table (profile p.w.toReady k) (inner n c ε) := by
  let z : Support (rows A.A S q.p r).π n k := support p size room A S
  exact ⟨cap p size room S,p.item U size z,p.valid U size z,p.colors z k (by omega)⟩

def solve : Evaluation (Target C.B r S) (profile p.w.toReady k) (inner n c ε) := by
  let z := (job U p size room A q S r).solve (board A.A S)
    (based A.A S) (keysOf S) (generates S)
  exact ⟨send S r z.state,correct A.A S q.p r z.state z.correct,z.spent,z.paid⟩

end QIso.FibreGate

