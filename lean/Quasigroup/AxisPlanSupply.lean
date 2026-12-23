import Quasigroup.AxisPlanAssemble
import Quasigroup.AxisPlanActual

/-! Discharge the geometric input of the prime scan for every permitted alignment. The plan is chosen once for all coefficient primes, including those that delete every row. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisPlan
open SliceLift GridPanel CentralOrbit AxisProduct
open Module Clifford Tensor Tensor.Problem Tensor.Problem.NaturalAction Short
open FlagScan Finest SmallMove PrimeCuts Isolation QuotientScan
universe u v w
variable {G : Type u} [Group G] {I : Type u} [Fintype I]
    {c d z L B m N : ℕ} (D : I → Input G)
    (P : Parameters c d z L B)
    (large : 256*(allowance B z + 1)^3 < B*d^2)
    {r : ℕ} (ok : 0 < r) (room : 4*(L*d) ≤ r)
set_option synthInstance.maxHeartbeats 290000
set_option maxHeartbeats 3420000
set_option synthInstance.maxSize 15900

def supply : Supply (L := L) D large r (2^(28*(L*d))) := by
  intro K _ f E vol _ Y _ _ π h P₀ w p _ _ _
  let D₀ := ResidualScan.restrict D f
  let A := actual D₀ E P large π h
  exact ⟨design h A,geometry h A (posAt D₀ E) (total D₀ E vol) room ok P₀ w⟩

variable {X : Type w} [MulAction G X] [Finite X] {U : List X}
    (base : Sims.Base (⊤ : Subgroup G) U) (pts : Nat.card X ≤ 2^r)
    (vol : PrimeCuts.volume D ≤ 2^(L*d)) (facts : ClassicalFacts.{u,u,u} c)

include P large room ok in
def hard : ResidualScan.Hard D d z L m (B*d^2) N :=
  AxisProduct.program D P large base pts vol facts (supply D P large ok room)

end QIso.AxisPlan

