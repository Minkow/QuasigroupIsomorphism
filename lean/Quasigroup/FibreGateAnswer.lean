import Quasigroup.FibreGatePrice
import Quasigroup.FibreArcData
import Quasigroup.FibreLinearData
import Quasigroup.FibreWindowRun

/-! A nonabelian terminal result now comes from the complete marked calculation. The additive leaf uses a charged root comparison and a local elimination. The remaining semantic answer is confined to the nonsoluble residual image. -/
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

variable (v₀ : C.Ready) (h : C.A.Full) (D : SimpleBuild C.K)

def answer : FibreGrid.Reply (C.simple v₀ h D).points
    (FibreMeter.price (profile p.w.toReady k) (rate n c ε)) := by
  letI (i : D.Index) : Fintype (D.Factor i) := Fintype.ofFinite _
  let M := route (D.flat C.D) (FibreNode.nonab D) p.law.pair
  let L := start U p size room t A q D M
  let z := FibreGrid.project C.D C.B D A.A.base A.A.based
    (engine p size room t A D) L (steps n k D)
  have eq : (C.simple v₀ h D).points = D.projection C.D C.B (steps n k D) :=
    (C.simple v₀ h D).image.trans (D.at_limit h v₀ (enough p size room t D)).symm
  refine ⟨⟨z.state,?_,z.thin⟩,z.spent,z.paid.trans (paid p size t D)⟩
  rw [eq]
  exact z.ok

def terminal (last : entire C.K) : FibreLeaf.Data (C.terminal v₀ h last) ×
    {z : ℕ // z ≤ ⌊FibreMeter.price (profile p.w.toReady k) (rate n c ε)⌋₊} := by
  unfold Call.terminal
  split
  next e =>
    let D := SimpleBuild.of_leaf last e
    let z := answer U p size room t A q v₀ h D
    exact ⟨FibreArc.simpleData t A.A v₀ h D z.toSmall,z.spent,Nat.le_floor z.paid⟩
  next ne =>
    letI : Fact (prime C.K).Prime := ⟨(Active.vector last ne).1⟩
    let chart := Chart.ofLeaf last ne
    let z := FibreWindow.run p size room t A chart v₀ U q ne
    exact ⟨FibreLinear.data t A.A v₀ chart z.toSmall,z.spent,Nat.le_floor z.paid⟩

end QIso.FibreGate

