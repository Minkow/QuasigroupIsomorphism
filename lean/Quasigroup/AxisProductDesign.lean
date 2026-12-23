import Quasigroup.AxisProductAction

/-! Choose the local homomorphisms explicitly. The test menu and the geometric slots must use the same maps. Existence of some unmarked test is insufficient. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisProduct
open Gluing Tensor AxisSteps Subgroup Separation InnerLayer SliceLift
universe u v w t i j
variable {G : Type u} [Group G] {ι : Type u} {C : ι → Type u} [∀ i, Group (C i)]
    {π : G →* ∀ i, C i} {L : Type v} [Group L] {ρ : G →* L}
    {a b m p : ℕ} {pn : ι → ℕ} (d : Chart π pn a b)
    (central : ⁅finalPart G a,π.ker⁆ ≤ ρ.ker)
set_option maxHeartbeats 1180000
set_option synthInstance.maxSize 8300
open Separation.Cover Tensor

/-- The geometric interpretation will be supplied for these exact homomorphisms. -/
structure Design (π : G →* ∀ i, C i) (pn : ι → ℕ) (a b : ℕ) where
  chart : Chart π pn a b
  data : ∀ i, Test (middle (localRead π a i)) (pn i) a b

namespace Design
variable [Finite G] [Fintype ι] [IsSolvable π.ker] (v : Design π pn a b)
    (large : 256*(b+1)^3 < a) [Fact p.Prime]
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 179000

def recipe (p : ℕ) [Fact p.Prime] := menu v.data large v.chart.atlas p

def atRow (s : Fin 3 → Match pn p) (j : Fin 3) : component π a (SliceLift.index s j) :=
  returnTo (z := roof π a) v.chart.full v.chart.central_perfect _ _
    ⟨((v.recipe large p).covered s).t j,((v.recipe large p).covered s).pos j⟩

def family (s : Fin 3 → Match pn p) (j : Fin 3) := (v.atRow large s j).val

theorem upstairs (s : Fin 3 → Match pn p) (j : Fin 3) :
    QuotientGroup.mk' (part (localRead π a (SliceLift.index s j))) (v.atRow large s j) =
      slot v.data large (SliceLift.index s j) (s j).property (letter p a j) := by
  let u := ((v.recipe large p).covered s)
  let x : localGroup π (roof π a) (SliceLift.index s j) := ⟨u.t j,u.pos j⟩
  have h := graph (z := roof π a) (n := a) (i := SliceLift.index s j) v.chart.full v.chart.central_perfect
    (QuotientGroup.mk' (part (localRead π a (SliceLift.index s j)))) (fun _ => rfl) (central _)
  refine (DFunLike.congr_fun h x).trans ?_
  change up π (roof π a) (u.t j) (SliceLift.index s j) = _
  rw [u.at_slot]
  exact on_axis _ _ (SliceLift.index s) (first a) j (s j).property

open Short Gluing
variable {I : Type u} [Finite I] (σ : G →* Equiv.Perm I)
    {member : G → List G → Bool} (ok : ∀ g S, member g S = true ↔ g ∈ groupOf S)
    {N : ℕ} (bound : Nat.card I ≤ N)
def Active (p : ℕ) [Fact p.Prime] :=
  letI := Adic.perm σ (ZMod p)
  ∀ {V : Type u} [AddCommGroup V] [DistribMulAction G V] [Finite V],
    Section G (I → ZMod p) V → (∀ y : V, p • y = 0) →
    (∀ s : Fin 3 → Match pn p, wordAct V (v.family large s) [0,1,2] = 0) →
    (∀ i, p ≠ pn i → component π a i ≤ (additiveRep G V).ker) →
    (∃ i : Match pn p, ¬component π a i.val ≤ (additiveRep G V).ker) → Calls.Solver G V

def prepared (h : v.Active large σ p) : Adic.Prepared σ p a :=
  plan (v.recipe large p) σ ok bound (by
    intro V _ _ _ R tor pass quiet act
    have e (i : ι) := intrinsic v.chart.full v.chart.central_perfect v.chart.onto_roof (additiveRep G V)
      (v.chart.axis_perfect i)
    apply h R tor pass (fun i r => (e i).mp (quiet i r))
    exact act.imp fun i a => mt (e i.val).mpr a)

end Design

end QIso.AxisProduct

