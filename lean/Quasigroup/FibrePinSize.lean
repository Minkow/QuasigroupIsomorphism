import Quasigroup.FibrePinReturn
import Quasigroup.FibreReadBase

/-! Saving one coordinate adds at most k times the rounded logarithm to the group order in bits. The row count does not change. The support estimate is uniform at every depth. -/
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

def support : Support (s.old A.A) n k where
  A := s.board t A.A
  based := s.based t A.A
  width := (s.degree t A.A).trans (A.A.covers.trans (A.paid.trans (by omega)))
  bound := (FibreScale.image p.w size room C).add (s.project A.A) (b := 1)
    p.w.core.big (by rw [Nat.mul_one]; exact s.bound t A.A)

include p t size room in
theorem order : Nat.card (s.Joint A.A) ≤ 2^((6+2*k)*costLog n*costLog n) := by
  let f := s.project A.A
  have h := (Nat.card_le_card_of_injective _ f.range.subtype_injective).trans
    ((Nat.card_le_card_of_injective _ C.proj.range.subtype_injective).trans
      (FibreLink.full p.w.toReady size room (p.p.order p.w.toReady) C))
  have l : Nat.card f.ker ≤ 2^(k*costLog n*costLog n) := by
    have b := (s.bound t A.A).trans (Nat.pow_le_pow_left (binary p.w.core.big) k)
    rw [←pow_mul,Nat.mul_comm] at b
    exact b.trans (Nat.pow_le_pow_right (by decide)
      (Nat.le_mul_of_pos_right _ (by unfold costLog; omega)))
  rw [f.ker.card_eq_card_quotient_mul_card_subgroup,
    Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv]
  refine (Nat.mul_le_mul h l).trans_eq ?_
  rw [←pow_add]
  ring_nf

include p t size room in
theorem cap : (profile p.w.toReady (2*k)).Bounds (s.Joint A.A) (V.Strip 3) (V.Strip 3) :=
  ⟨s.order p size room t A,FibreLink.positions p.w.toReady size V .base,
    FibreLink.positions p.w.toReady size V .base⟩

end Cut

end QIso.FibrePin

