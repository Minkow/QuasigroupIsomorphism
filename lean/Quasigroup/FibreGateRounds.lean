import Quasigroup.FibreGateOrder
import Quasigroup.FibreGateEngine

/-! The schedule reads only the position count and the original size parameters. No evaluation of the order of the lift group is needed to terminate the refinement. -/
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

def steps (n k : ℕ) (D : SimpleBuild C.K) :=
  Fintype.card D.Index ^ 4 * (3*(FibrePrice.scale n k)^4+1)
def tasks (n k : ℕ) (D : SimpleBuild C.K) :=
  (1+steps n k D)*FibreGrid.count D.Index (Label D.Factor)+1

include size t
include p room in
theorem enough : D.rounds C.H ≤ steps n k D := by
  have h := Nat.pow_le_pow_left (order p size room t) 3
  rw [←pow_mul,mul_comm _ 3] at h
  have q := Nat.log_mono_right (b := 2) h
  rw [Nat.log_pow (by decide)] at q
  exact Nat.mul_le_mul_left _ (Nat.succ_le_succ q)

omit [Finite O] in
theorem rounds (big : 2 ≤ n) : steps n k D ≤ (FibrePrice.scale n k)^17 := by
  let S := FibrePrice.scale n k
  have h : 6 ≤ S := (FibrePrice.basics big k).1
  have v : 3*S^4+1 ≤ S^5 := by
    rw [show S^5 = S*S^4 from pow_succ' _ _]
    have w := Nat.mul_le_mul_right (S^4) h
    have : 0 < S^4 := Nat.pow_pos (by omega)
    omega
  exact (Nat.mul_le_mul (Nat.pow_le_pow_left (points size t D big) 4) v).trans_eq (by ring)

omit [Finite O] in
theorem entries (big : 2 ≤ n) :
    FibreGrid.count D.Index (Label D.Factor) ≤ (FibrePrice.scale n k)^14 := by
  have x : Nat.card D.Index ≤ (FibrePrice.scale n k)^3 :=
    Nat.card_eq_fintype_card.trans_le (points size t D big)
  exact (Nat.mul_le_mul (Nat.pow_le_pow_left x 2)
    (Nat.pow_le_pow_left (labels size t D big) 2)).trans_eq (by ring)

omit [Finite O] in
theorem total (big : 2 ≤ n) : tasks n k D ≤ (FibrePrice.scale n k)^32 := by
  let S := FibrePrice.scale n k
  have h : 6 ≤ S := (FibrePrice.basics big k).1
  have v : 1+steps n k D ≤ 2*S^17 := by
    have q : steps n k D ≤ S^17 := rounds size t D big
    have : 0 < S^17 := Nat.pow_pos (by omega)
    omega
  have j : (1+steps n k D)*FibreGrid.count D.Index (Label D.Factor) ≤ 2*S^31 :=
    (Nat.mul_le_mul v (entries size t D big)).trans_eq (by unfold S; ring)
  have w := Nat.mul_le_mul_right (S^31) h
  have : 0 < S^31 := Nat.pow_pos (by omega)
  unfold tasks
  change _ + 1 ≤ S^32
  rw [pow_succ']
  omega

end QIso.FibreGate

