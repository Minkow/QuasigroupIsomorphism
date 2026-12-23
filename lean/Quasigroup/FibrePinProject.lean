import Quasigroup.FibrePinEntry

/-! Compute the entire unary projection over the actual image group. The outer comparison calls one inner row-family procedure at each original or translated cell. -/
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

def task : FibreMeter.Task (seen (C := C) .unary) (profile p.w.toReady k) (rate n c ε) := by
  let B := p.group size room A
  let l := FibreLink.uniform (V := V) (k := k) p.w.toReady size room (p.p.order p.w.toReady)
  refine ⟨sizes .unary (l.cap C .unary),
    fun g L x y => (entry U p size room t A q g L x y).val,?_,
    FibreScale.colors p.w p.top (p.access B)⟩
  exact fun g L x y => (entry U p size room t A q g L x y).property

def unary : Receipt C .unary (profile p.w.toReady k) (rate n c ε) :=
  FibreMeter.project t A.A .unary (task U p size room t A q)

end QIso.FibrePin

