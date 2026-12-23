import Quasigroup.FibreResidualEvaluate

/-! Only singleton dual positions are used for the residual permutation section. Their number fits the enlarged board even when the annihilator was computed with much larger private systems. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreResidual
open Glue Glue.Active Gluing Short Schreier Family FibrePass FibreRead FibreAction FibreScale FibreMeter
open Clifford PrimeCuts KnownBoard RowCost
universe u
variable {α O T : Type u} [Fintype α] [Group O] [Finite O] {P : Table α} {V : Family P}
    {n k c m : ℕ} {ε : ℝ} {C : Call V 3 (fun _ => (k:ℝ)*m) O}
    (p : Provider O n k c ε) (size : Fintype.card α ≤ n)
    (room : m ≤ costLog n) (t : Input C T n k) (A : Frame C (maximum n k))
    {a : ℕ} [Fact a.Prime] (f : Chart a C.K) (S : Slots (C.D.linear f) a)
set_option maxHeartbeats 4200000
set_option synthInstance.maxSize 25000
set_option synthInstance.maxHeartbeats 370000

variable (M : C.Ready) (ne : prime C.K ≠ 0)

open FibreWindow
variable (s : InputStage f S M n ε)

include p size t in
theorem positions :
    Nat.card (Probe (f.equations C.A)) ≤ FibreScale.enlarge n ε := by
  let B := FibrePrice.scale n k
  have big := p.w.core.big
  obtain ⟨(h : 6 ≤ B),i,_,_⟩ := FibrePrice.basics big k
  have u : n ≤ B := (Nat.le_add_right n 4).trans i
  have v : n^k ≤ B := le_max_right _ _
  have a := FibreTrail.triples size big V
  have b := probe_size (L := f.equations C.A)
    (fun j => (f.equations C.A).quotient_size j j.property.2 (by omega : 0 < n)
      (FibreSlot.cap t f))
  have r : n^6*n^(k*3) ≤ B^9 := by
    rw [pow_mul]
    exact (Nat.mul_le_mul (Nat.pow_le_pow_left u 6)
      (Nat.pow_le_pow_left v 3)).trans_eq (by ring)
  refine b.trans ((Nat.add_le_add_right (le_trans (b := n^6*n^(k*3)) (Nat.mul_le_mul_right _ a) r) 1).trans ?_)
  refine le_trans (b := B^10) ?_ ((Nat.pow_le_pow_right (by omega : 0 < B)
    (by decide : 10 ≤ 100)).trans (FibreScale.scale p.w p.top))
  rw [pow_succ]
  nlinarith [Nat.one_le_pow 9 B (by omega)]

end QIso.FibreResidual

