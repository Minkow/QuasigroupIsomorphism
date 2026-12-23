import Quasigroup.FinestReading
import Quasigroup.FinestReadFamily

/-! The exact restriction on a completely arbitrary composition series has faithful representatives when the projective action premise is also available. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Finest
open Module CyclicScan Subgroup
universe u v w
variable {G : Type u} [Group G] {p : ℕ} [Fact p.Prime]
  {V : Type u} [AddCommGroup V] [Module (ZMod p) V] [DistribMulAction G V]

open Tensor Tensor.Problem Clifford
variable {I : Type u}
open Gluing Tensor.Problem.NaturalAction

variable {d l c : ℕ}
open Cut

set_option synthInstance.maxHeartbeats 125000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 900000

variable [Finite G] (S : Series p G V)
  (law : PrimitiveLaw.{u,u,u} p c) (graphs : ProjectiveLaw.{u,u,u} p)
  (f : Function.Injective (SmallSlot.action G V))
  (cap : finrank (ZMod p) V ≤ d) (budget : needed c d ≤ l^2) (extra : 35*d ≤ l^2)

include graphs extra in
theorem Series.faithful :
    ∀ j, Function.Injective ((S.result law f cap budget).read j) :=
  faithful_family S.blocks (S.sum_le cap) budget law S.changeGroup S.full (S.soluble f)
    (S.kernel_eq f) extra graphs

include law graphs f cap budget extra in
theorem exact_rows [FiniteDimensional (ZMod p) V] :
    ∃ A : QuasiCut G p d l, ∀ i, Function.Injective (A.read i) :=
  ⟨(Series.choose p G V).result law f cap budget,
    (Series.choose p G V).faithful law graphs f cap budget extra⟩

end QIso.Finest

