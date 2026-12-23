import Quasigroup.RebuiltOrder

/-! Charge ordinary calls and complete name refinements to the same visits. The additional factor n+2 fits in one unit of the exponent. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Rebuilt
open Stack Geometry Agenda Equiv Follow KnownBoard PrimeCuts
variable {n c : ℕ} {ε : ℝ} (law : Laws.{0} c) (w : FibreScale.Ready n c ε)
    (P Q : Table (Fin n))
set_option maxHeartbeats 3700000
set_option synthInstance.maxSize 21000
set_option synthInstance.maxHeartbeats 360000

def coefficient (c : ℕ) := 6*(coeff:ℝ)+18 + 1 + (ShearBill.coefficient 2 (BatchFee.step c) + 17)

def limit (n c : ℕ) (ε : ℝ) :=
  (2:ℝ)^(coefficient c * KnownBoard.exponent n ε)

include w in
theorem absorb : Tally.limit n ε * BatchVisit.combined n c ε ≤ limit n c ε := by
  let E := KnownBoard.exponent n ε
  refine (mul_le_mul_of_nonneg_left (BatchVisit.combined_le w.toReady)
    (by unfold Tally.limit; positivity)).trans_eq ?_
  change (2:ℝ)^((6*(coeff:ℝ)+18)*E) * (2^E*2^((ShearBill.coefficient 2 (BatchFee.step c)+17)*E)) =
    2^(coefficient c*E)
  rw [←Real.rpow_add (by norm_num),←Real.rpow_add (by norm_num)]
  congr 1
  unfold coefficient
  ring

end QIso.Rebuilt

