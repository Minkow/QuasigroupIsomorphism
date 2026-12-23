import Quasigroup.AxisLetterMenu

/-! Coverage for exactly the tests consumed by the prime solver built from the marked design. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisLetter
open Gluing Tensor AxisSteps Subgroup Separation InnerLayer SliceLift AxisProduct Short
universe u
variable {G : Type u} [Group G] {ι : Type u} {C : ι → Type u} [∀ i, Group (C i)]
    {π : G →* ∀ i, C i} {a b p : ℕ} {pn : ι → ℕ}
    [Finite G] [Fintype ι] [IsSolvable π.ker] (v : Design π pn a b)
    (large : 256*(b+1)^3 < a) [Fact p.Prime]
    {I : Type u} [Finite I] (σ : G →* Equiv.Perm I)
    {member : G → List G → Bool} (ok : ∀ g S, member g S = true ↔ g ∈ groupOf S)
    {N : ℕ} (bound : Nat.card I ≤ N)
set_option maxHeartbeats 2050000
set_option synthInstance.maxSize 16800
set_option synthInstance.maxHeartbeats 210000

open AxisScreen AxisHold AxisPlace
variable {n δ r b₀ : ℕ} (many : ∀ j, 3*n ≤ 4*(v.data j).m)
    (amp : ∀ j, Ample n (pn j) δ r b₀)
    (room : Room δ a r) (fitK : 6*δ ≤ 12*b₀*r)

include many amp room fitK
theorem prepared (h : v.Active large σ p) (t : Fin 3 → G)
    (ht : t ∈ (AxisWitness.prepared v large σ ok bound h).tests) :
    Covered t p δ a (10812*b₀) :=
  menu v.data large v.chart.atlas many amp room fitK t ht

end QIso.AxisLetter

