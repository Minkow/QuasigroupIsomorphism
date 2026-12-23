import Quasigroup.FibreGateSize

/-! The full lift group need not fit the base solver. Only its logarithmic order enters the number of rounds. These estimates hold for every recursive call. -/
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

theorem dim (big : 2 ≤ n) : costLog n * k * n ≤ (FibrePrice.scale n k)^3 := by
  obtain ⟨_,v,a,b⟩ := FibrePrice.basics big k
  exact (Nat.mul_le_mul (Nat.mul_le_mul a b) ((Nat.le_add_right n 4).trans v)).trans_eq
    (by ring)

include size t
omit [Finite O] in
theorem points (big : 2 ≤ n) : Fintype.card D.Index ≤ (FibrePrice.scale n k)^3 :=
  (indices size t D big).trans (dim (k := k) big)

include p room in
theorem order : Nat.card C.H ≤ 2^((FibrePrice.scale n k)^4) := by
  let S := FibrePrice.scale n k
  have big := p.w.core.big
  obtain ⟨(h : 6 ≤ S),_,a,b⟩ := FibrePrice.basics big k
  have u : (6+k)*costLog n*costLog n ≤ 2*S^3 :=
    (Nat.mul_le_mul (Nat.mul_le_mul (show 6+k ≤ 2*S by omega) a) a).trans_eq (by ring)
  have e : (6+k)*costLog n*costLog n + costLog n*k*n ≤ S^4 := by
    refine (Nat.add_le_add u (dim (k := k) big)).trans ?_
    rw [show S^4 = S*S^3 from pow_succ' _ _]
    change 2*S^3 + S^3 ≤ S*S^3
    rw [show 2*S^3 + S^3 = 3*S^3 by ring]
    exact Nat.mul_le_mul_right _ (by omega)
  rw [C.proj.ker.card_eq_card_quotient_mul_card_subgroup,
    Nat.card_congr (QuotientGroup.quotientKerEquivRange C.proj).toEquiv,
    ←Nat.card_congr C.D.asKernel.toEquiv]
  refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < 2) e)
  rw [pow_add]
  exact Nat.mul_le_mul ((Nat.card_le_card_of_injective _ C.proj.range.subtype_injective).trans
    (FibreLink.full p.w.toReady size room (p.p.order p.w.toReady) C)) (active size t big)

end QIso.FibreGate

