import Quasigroup.FlagScanDegree
import Quasigroup.FlagScanEarly
import Quasigroup.SmallMovePull

/-! Exact generators of the p-core in a faithful prime-field action, without a classification input, a primitive decomposition or a large-group search. -/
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


namespace Equipped
variable (E : Equipped p G V)

open SmallMove
variable (A : Deck V) (S : List G)

local instance motionOn : MulAction E.flag.W E.Points := E.motion
local instance eqOn : DecidableEq E.Points := E.eqPoints
local instance finiteOn : Finite E.Points := E.pointsFinite

theorem bound : Nat.card E.Points + Nat.card V ≤ 2*p^A.vectors.length := by
  rw [A.order p,A.length p,two_mul]
  exact Nat.add_le_add E.degree le_rfl

def kernelKeys : List G :=
  letI := A.dec
  let U := A.vectors
  let b := 2*p^U.length
  let B := shortKeys U b S
  let K := (Sims.lifter E.flag.changeGroup E.probes U b B).kernel
  shortKeys U b K

variable [Finite G] (gen : groupOf S = ⊤) (f : Function.Injective (SmallSlot.action G V))
include gen f

theorem kernel_exact :
    groupOf (E.kernelKeys A S) = core p G ∧ 2^(E.kernelKeys A S).length ≤ Nat.card G := by
  letI := A.dec
  letI := A.present
  have b := E.bound A
  have y : Nat.card V ≤ 2*p^A.vectors.length := by omega
  have v := A.base f p
  have g := short_gen A.vectors _ S v y gen
  have k := (Sims.lifter_exact E.flag.changeGroup E.probes A.vectors b E.probes_base v
    (shortKeys A.vectors (2*p^A.vectors.length) S)).kernel
  rw [g,top_inf_eq,E.flag.kernel_eq f] at k
  have dec := Sims.decides y v
  simp only [kernelKeys,shortKeys,Sims.chosen] at k ⊢
  refine ⟨(Short.generates dec _).trans k,(Short.short dec _).trans ?_⟩
  exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

end Equipped
end QIso.FlagScan

