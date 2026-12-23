import Quasigroup.AxisWitnessMenu

/-! The marked tests give the same prime-field solver contract, including the case with no rows in the coefficient characteristic. Only the tests on matching rows enter the geometric construction. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisWitness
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

def prepared (h : v.Active large σ p) : Adic.Prepared σ p a :=
  plan (AxisWitness.menu v.data large v.chart.atlas p) σ ok bound (by
    intro V _ _ _ R tor pass quiet act
    have e (i : ι) := intrinsic v.chart.full v.chart.central_perfect v.chart.onto_roof
      (additiveRep G V) (v.chart.axis_perfect i)
    apply h R tor pass (fun i r => (e i).mp (quiet i r))
    exact act.imp fun i a => mt (e i.val).mpr a)

def missing (none : ∀ i, p ≠ pn i) : v.Active large σ p := by
  intro _ _ _ _ _ _ _ _ act
  exact False.elim (act.elim fun i _ => none i.val i.property.symm)

def tests (p : ℕ) [Fact p.Prime] :
    List (Fin 3 → G) :=
  (Finset.univ : Finset (SliceLift.Label pn p)).toList.map
    (AxisWitness.menu v.data large v.chart.atlas p).test

theorem listed (h : v.Active large σ p) (s : Fin 3 → G) :
    s ∈ tests v large p ↔ s ∈ (prepared v large σ ok bound h).tests := by
  simp only [tests,List.mem_map,Finset.mem_toList,Finset.mem_univ,true_and]
  rfl

theorem length (p : ℕ) [Fact p.Prime] :
    (tests v large p).length ≤ (Fintype.card ι)^3 + Fintype.card ι := by
  rw [tests,List.length_map,Finset.length_toList,Finset.card_univ,←Nat.card_eq_fintype_card]
  exact SliceLift.count_le

end QIso.AxisWitness

