import Quasigroup.FlagScanCollect
import Quasigroup.FlagScanCore

/-! Plug in the joint quotient, its ordered basis, the measured degree, and the actual dimension. The initial characteristic domain is independent of the chosen series and layouts. -/
set_option autoImplicit false
namespace QIso.FlagScan
open Module Submodule CyclicScan Short Finest Gluing Tensor
universe u
variable {p : ℕ} [Fact p.Prime] {V : Type u} [AddCommGroup V] [Module (ZMod p) V]
  {G : Type u} [Group G] [DistribMulAction G V]
  {D : Submodule (ZMod p) V} (h : InvariantUnder G D.toAddSubgroup)
set_option maxHeartbeats 490000

open Clifford Tensor.Problem Tensor.Problem.NaturalAction
set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1200000

variable [Finite G] (A : Deck V) (S : List G) (gen : groupOf S = ⊤)
namespace Equipped
variable (E : Equipped p G V)
local instance actOn : MulAction E.flag.W E.Points := E.motion
local instance decOn : DecidableEq E.Points := E.eqPoints
local instance finiteProbes : Finite E.Points := E.pointsFinite

def scan (l : ℕ) :=
  let d := A.vectors.length
  (E.bundle gen).collect E.probes A S E.flag.changeGroup (2*p^d) d l ((p.log2+1)*d^2)

def output (l : ℕ) : List G :=
  if E.narrow l then E.kernelKeys A S else scan A S gen E l

theorem small_exact {l : ℕ} (f : Function.Injective (SmallSlot.action G V))
    (h : E.narrow l = true) :
    let R := output A S gen E l
    groupOf R = domain p l G ∧ 2^R.length ≤ Nat.card G := by
  rw [output,if_pos h,E.early f h,E.flag.kernel_eq f]
  exact E.kernel_exact A S gen f

theorem output_exact {c l : ℕ} (f : Function.Injective (SmallSlot.action G V))
    (law : PrimitiveLaw.{u,u,u} p c) (cheap : needed c A.vectors.length ≤ l^2/2)
    (large : 8*A.vectors.length ≤ l^2/2) :
    let R := output A S gen E l
    groupOf R = domain p l G ∧ 2^R.length ≤ Nat.card G := by
  by_cases h : E.narrow l = true
  · exact small_exact A S gen E f h
  letI := A.present
  rw [output,if_neg h]
  exact Bundle.collect_exact (E.bundle gen) E.probes A S E.flag.changeGroup gen E.flag.full
    (A.base f p) E.probes_base (E.bound A) ((E.volume gen).le.trans_eq (A.length p).symm)
    law cheap large (A.bits f p) (E.flag.kernel_eq f)

end Equipped
end QIso.FlagScan
