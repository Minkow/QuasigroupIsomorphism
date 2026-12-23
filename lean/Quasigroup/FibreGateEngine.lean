import Quasigroup.FibreGateSize
import Quasigroup.FibreMeetAccess

/-! All new searches run on the visible projection group. The cost of evaluating every middle mark in a single comparison fits the inner tariff, before counting matrix searches. -/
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
open Finset
variable (D : SimpleBuild C.K)

include p size room t in
theorem cap_simple :
    (profile p.w.toReady k).Bounds C.proj.range D.Index D.Index :=
  ⟨(Nat.card_le_card_of_injective _ C.proj.range.subtype_injective).trans
    (FibreLink.full p.w.toReady size room (p.p.order p.w.toReady) C),
    short p size t D,short p size t D⟩

include p size t in
theorem small : Nat.card (Label D.Factor) ≤ enlarge n ε := by
  have w := (FibrePrice.basics p.w.core.big k).1
  exact (labels size t D p.w.core.big).trans
    ((Nat.pow_le_pow_right (by omega) (by decide : 4 ≤ 100)).trans (FibreScale.scale p.w p.top))

def engine : FibreGrid.Engine C.proj.range D.Index (Label D.Factor)
    (profile p.w.toReady k) (inner n c ε)
    (NameBoard.budget (enlarge n ε) c (tune ε)) where
  A := (p.group size room A).A
  based := (p.group size room A).based
  S := FibreMeter.gens t
  full := FibreMeter.full t
  cap := cap_simple p size room t D
  q := FibreMeet.meet p (p.group size room A)
  colors := p.colors (p.group size room A) k (by omega)
  pos := by unfold NameBoard.budget; positivity
  room := by
    refine le_trans ?_ (row_price p.w)
    apply mul_le_mul_of_nonneg_right _ (by unfold NameBoard.budget; positivity)
    exact Nat.cast_le.mpr (Nat.add_le_add (small p size t D) (by decide))

end QIso.FibreGate

