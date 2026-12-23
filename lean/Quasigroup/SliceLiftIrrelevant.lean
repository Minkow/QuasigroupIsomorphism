import Quasigroup.SliceLiftActive

/-! One diagonal test per unmatched row suffices whenever the matching rows already act trivially on the position set. Neither a large window nor a defining-characteristic solver is needed. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.SliceLift
open Separation Subgroup InnerLayer
universe u
variable {G : Type u} [Group G] {ι : Type u} {W C : ι → Type u}
    [∀ i, Group (C i)] [∀ i, Group (W i)] {π : G →* ∀ i, C i} {z : ∀ i, W i →* C i}
    {pn : ι → ℕ} {a b p : ℕ}
set_option maxHeartbeats 960000

open Separation.Cover Tensor
namespace Chart
variable [Finite G] [Fintype ι] [IsSolvable π.ker] (v : Chart π pn a b)
    (large : 256*(b+1)^3 < a) [Fact p.Prime]
set_option maxHeartbeats 1720000
set_option synthInstance.maxHeartbeats 164000

open Short Gluing
variable {I : Type u} [Finite I] (σ : G →* Equiv.Perm I)
    {member : G → List G → Bool} (ok : ∀ g S, member g S = true ↔ g ∈ groupOf S)
    {N : ℕ} (bound : Nat.card I ≤ N)
variable (p : ℕ) [Fact p.Prime]

def chosen (i : Rest pn p) : Probe (send π (roof π a) i.val) p a :=
  Classical.choice (single v.atlas i.val i.property)

def crossWords (i : Rest pn p) :=
  diagonal (send π (roof π a) i.val (v.chosen p i).x)

def irrelevant (quiet : ∀ i, pn i = p → component π a i ≤ σ.ker) : Adic.Prepared σ p a where
  tests := Set.range (v.crossWords p)
  valid := by
    rintro _ ⟨i,rfl⟩
    exact (v.chosen p i).valid
  solve := by
    letI := Adic.perm σ (ZMod p)
    intro V _ _ _ R pass
    have tor := Mixed.prime_killed σ R
    apply Mixed.affine tor ((Soluble.Linear.permutation σ (ZMod p) bound).section_of R) _ ok
    apply (soluble_iff v.atlas (additiveRep G V)).mpr
    intro i
    by_cases h : pn i = p
    · apply (intrinsic v.full v.central_perfect v.onto_roof _ (v.axis_perfect i)).mpr
      exact (quiet i h).trans (Mixed.section_action σ R)
    let j : Rest pn p := ⟨i,Ne.symm h⟩
    exact (v.chosen p j).forces tor (additiveRep G V) (pass _ ⟨j,rfl⟩)

end Chart

end QIso.SliceLift

