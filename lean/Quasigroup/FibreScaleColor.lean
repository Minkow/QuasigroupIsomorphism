import Quasigroup.FibreMeterRates
import Quasigroup.FibreScaleCurrent
import Quasigroup.BatchBookColors

/-! Use the actual subgroup color solver on the enlarged board. Keep the returned weight and transport its bound to the original order. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.FibreScale
open Short Schreier Glue Factors KnownBoard Clifford PrimeCuts FibreLink
universe u
variable {n c k : ℕ} {ε : ℝ}
set_option maxHeartbeats 3600000
set_option synthInstance.maxSize 19000
set_option synthInstance.maxHeartbeats 360000
variable (w : Ready n c ε)
include w
variable (top : k ≤ tableZ n ε ^ 6)
include top

open FibreMeter
def rate (n c : ℕ) (ε : ℝ) : Rate := ⟨n,BatchFee.step c,ε⟩

variable {G : Type u} [Group G] (B : BatchWalk.Access G (enlarge n ε) c (tune ε))

include w in
omit [Group G] top in
theorem fee_le :
    KnownBoard.fee (enlarge n ε) (BatchFee.step c) (tune ε) ≤
      KnownBoard.fee n (BatchFee.step c) ε := by
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  exact mul_le_mul_of_nonneg_left (exponent w) (KnownBoard.coeff_nn _)

def colors : Colors G (rate n c ε) (profile w.toReady k).slots where
  ask _ _ _ S D f h :=
    let t := BatchBook.colors B w.lifted S D f h
    ⟨t.state,t.weight,t.paid.trans (fee_le w)⟩
  ok _ _ _ S D h e f g := BatchBook.colors_ok B w.lifted S D f g h (e.trans (slots w top))

end QIso.FibreScale

