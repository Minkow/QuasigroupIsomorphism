import Quasigroup.FibreGatePage
import Quasigroup.FibreScaleSmall

/-! Distinguish the simple-position count from the number of marks. The former costs a sum of logarithms, the latter at most the square of the sum of orders. -/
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

include size t
omit [Finite O] in
theorem active (big : 2 ≤ n) : C.activeSize ≤ 2^(costLog n*k*n) := by
  have h := prod_le_prod' (s := univ) (fun i _ => t.cap i)
  rw [prod_const,card_univ] at h
  rw [Call.activeSize,Glue.Active.size,Nat.card_pi]
  refine h.trans ?_
  rw [pow_mul,pow_mul]
  have c : Fintype.card V.Names ≤ n := Nat.card_eq_fintype_card.symm.trans_le
    (V.index_count.trans size)
  exact (Nat.pow_le_pow_left (Nat.pow_le_pow_left (binary big) _) _).trans
    (Nat.pow_le_pow_right (by positivity) c)

omit [Finite O] in
theorem indices (big : 2 ≤ n) : Fintype.card D.Index ≤ costLog n*k*n :=
  (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((FibreNode.positions D).trans (active size t big))

omit [Finite O] in
theorem labels (big : 2 ≤ n) :
    Nat.card (Label D.Factor) ≤ (FibrePrice.scale n k)^4 := by
  have e := sum_le_sum (s := univ) (fun i _ => t.cap i)
  rw [sum_const,card_univ,smul_eq_mul,←Nat.card_eq_fintype_card] at e
  have u : n ≤ FibrePrice.scale n k := (Nat.le_add_right _ _).trans (FibrePrice.basics big k).2.1
  have v : n^k ≤ FibrePrice.scale n k := le_max_right _ _
  have b := e.trans (Nat.mul_le_mul ((V.index_count.trans size).trans u) v)
  exact (FibreNode.space D).trans ((Nat.pow_le_pow_left b _).trans_eq (by ring))

include p in
theorem short : Nat.card D.Index ≤ 2^(6*costLog n) := by
  have f : tableZ n ε ^ 15 ≤ costLog n := by
    exact_mod_cast p.w.core.ready.fit.trans (log_upper p.w.core.big)
  have e : k ≤ costLog n := p.top.trans
    ((Nat.pow_le_pow_right (FibreLink.positive p.w.toReady) (by decide)).trans f)
  have a : costLog n ≤ 2^costLog n := (Nat.lt_two_pow_self).le
  rw [Nat.card_eq_fintype_card]
  refine (indices size t D p.w.core.big).trans ?_
  have g := Nat.mul_le_mul (Nat.mul_le_mul a (e.trans a)) (binary p.w.core.big)
  rw [←pow_add,←pow_add] at g
  exact g.trans (Nat.pow_le_pow_right (by decide) (by omega))

end QIso.FibreGate

