import Quasigroup.FibrePinSize

/-! Solve the inner matrix at the original tariff. The only entry procedure is the original row calculation. This call never asks for a unary projection. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibrePin
open Glue Glue.Active FibreAction FibreLink Equiv Short Schreier Finset
universe u
variable {I G H : Type u} [Group G] [Group H] {K : I → Type u} [∀ i, Group (K i)]
    {π : H →* G} (D : Extension K π) (B : Board H)
set_option maxHeartbeats 3300000
set_option synthInstance.maxSize 18000
set_option synthInstance.maxHeartbeats 350000
open Family FibreArchive FibrePass FibreRead FibreScale FibreMeter KnownBoard PrimeCuts Clifford
variable {α β δ O T : Type u} [Fintype α] [Group O] [Finite O] {P : Table α} {V : Family P}
    {n k c m : ℕ} {ε : ℝ} {C F : Call V 3 (fun _ => (k:ℝ)*m) O} {i j : V.Names}
    {Q : Table β} {w : Follow.Ink δ} {u : α → δ} {v : β → δ} {e : α ≃ β}
    (U : Origin F Q w u v e n k) (p : Provider O n k c ε) (size : Fintype.card α ≤ n)
    (room : m ≤ costLog n) (t : Input C T n k) (A : Frame C (maximum n k))
    (q : FibreArchive.Path F C n k)
namespace Cut
variable (s : Cut C i)

def job : FibreMeter.Task (s.rows t A.A q.p).table
    (profile p.w.toReady (2*k)) (inner n c ε) := by
  let B : Support (s.rows t A.A q.p).π n k := s.support p size room t A
  exact ⟨s.cap p size room t A,p.item U size B,p.valid U size B,p.colors B (2*k) le_rfl⟩

def solve : Evaluation s.target (profile p.w.toReady (2*k)) (inner n c ε) := by
  let z := (s.job U p size room t A q).solve (s.board t A.A)
    (s.based t A.A) (s.list t A.A) (s.generates t A.A)
  exact ⟨s.send A.A z.state,s.correct t A.A q.p _ z.correct,z.spent,z.paid⟩

end Cut

end QIso.FibrePin

