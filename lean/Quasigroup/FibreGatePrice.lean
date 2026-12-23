import Quasigroup.FibreGateRounds

/-! The two tariffs use precisely the same matrix limits. All cells of all rounds together have a smaller charge than one outer projection. The spare exponent is uniform in the growing batch size. -/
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


theorem pay (z : FibreScale.Ready n c ε) (L : Limits) (a : ℕ)
    (h : (a:ℝ) ≤ FibreScale.base n ε) :
    a * price L (inner n c ε) ≤ price L (rate n c ε) := by
  let R := FibreScale.base n ε
  let f := KnownBoard.fee n c ε
  have e : 2 ≤ R := FibreScale.two z
  have q : 1 ≤ f := FibreScale.one z c
  have g : (a:ℝ)*(1+f) ≤ R^2*f := by
    calc
      _ ≤ R*(1+f) := mul_le_mul_of_nonneg_right h (by linarith)
      _ ≤ R*(R*f) := mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
      _ = _ := by ring
  have w : R^2*f ≤ KnownBoard.fee n (BatchFee.step c) ε := by
    unfold R f FibreScale.base KnownBoard.fee
    rw [←Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),←Real.rpow_add (by norm_num),
      BatchFee.gap]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    linarith [exponent_ge z.core.toWindow]
  rw [FibreMeter.price,FibreMeter.price,mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    ((g.trans w).trans (le_add_of_nonneg_left zero_le_one)) (by positivity)

include p size t in
theorem paid :
    let L := profile p.w.toReady k
    let r := inner n c ε
    FibreGrid.Engine.total (FibreGrid.count D.Index (Label D.Factor) * price L r)
        D.Index (Label D.Factor) L r (steps n k D) ≤ price L (rate n c ε) := by
  have h := pay p.w (profile p.w.toReady k) (tasks n k D)
    (power p.w p.top (total size t D p.w.core.big) (by decide))
  refine le_trans ?_ h
  unfold FibreGrid.Engine.total tasks
  push_cast
  exact le_of_eq (by ring)

end QIso.FibreGate

