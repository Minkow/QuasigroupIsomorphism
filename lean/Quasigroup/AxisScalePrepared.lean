import Quasigroup.AxisScaleModel

/-! Return the plan together with an orbit estimate for its actual tests. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisScale
open PrimeCuts Gluing Tensor AxisSteps Subgroup Separation InnerLayer SliceLift AxisProduct Short
universe u
variable {G : Type u} [Group G] {ι : Type u} {C : ι → Type u} [∀ i, Group (C i)]
    {π : G →* ∀ i, C i} {d z B p : ℕ} {pn : ι → ℕ}
    [Finite G] [Fintype ι] [IsSolvable π.ker] (v : Design π pn (B*d^2) (allowance B z))
    (large : 256*(allowance B z+1)^3 < B*d^2) [Fact p.Prime]
    {I : Type u} [Finite I] (σ : G →* Equiv.Perm I)
    {member : G → List G → Bool} (ok : ∀ g S, member g S = true ↔ g ∈ groupOf S)
    {N : ℕ} (bound : Nat.card I ≤ N)
set_option maxHeartbeats 2050000
set_option synthInstance.maxSize 16800
set_option synthInstance.maxHeartbeats 210000

open AxisScreen AxisHold AxisPlace

structure Packed {G : Type u} [Group G] [Finite G] {I : Type u} [Finite I]
    (σ : G →* Equiv.Perm I) (p d a h : ℕ) where
  plan : Adic.Prepared σ p a
  cov : ∀ t ∈ plan.tests, Covered t p d a h

def prepare (w : Window d z B) (width : ∀ j, pn j ≤ 2^(2*z)) (h : v.Active large σ p) :
    Packed σ p d (B*d^2) (losses z) where
  plan := AxisWitness.prepared v large σ ok bound h
  cov := AxisLetter.prepared v large σ ok bound (fun j => w.capacity (v.data j).ratio)
    (fun j => w.ample (width j)) w.room w.lift_cost h

end QIso.AxisScale

