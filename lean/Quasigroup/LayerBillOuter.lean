import Quasigroup.LayerBillDigit
import Quasigroup.CallCostOuter

/-! The first quotient precedes the prime solver. Sum bills on the existing list of representatives without another factor for the index. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.LayerBill
open CallCost MatrixCost
open Gluing Gluing.Calls Short Glue Schreier Tensor
universe u v w
variable {G : Type u} [Group G] [Finite G] {M : Type v} [AddCommGroup M]
    [DistribMulAction G M] {A B : G → Prop} {n b c : ℕ}
set_option maxHeartbeats 1400000

variable {H J : Subgroup G} {test : G → Bool} (hit : ∀ g, test g = true ↔ g ∈ H)
    {member : G → List G → Bool} (ok : ∀ g S, member g S = true ↔ g ∈ groupOf S)
    (bound : H.index ≤ n) {solve : Solver H M} (d : Audit solve b)


def outer (fee : Detail d.read c) : Detail (firstCut hit ok bound d).read c := by
  intro S P w
  let q := partition H (internal S) hit ok bound (internal_all S)
  exact Bill.sum q.reps (fun t => (d.read q.keys (q.restricted P) (P.reset t w)).2.val)
    (fun t => fee q.keys (q.restricted P) (P.reset t w))

end QIso.LayerBill

