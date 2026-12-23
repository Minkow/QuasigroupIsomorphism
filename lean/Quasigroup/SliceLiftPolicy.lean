import Quasigroup.SliceLiftFilter
import Quasigroup.SliceLiftMenuSize

/-! Only prime-field sections on which at least one row of the right characteristic acts nontrivially can require further work. No nine-letter tests or support estimates are used here. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.SliceLift
open Separation Planes.PlanarSL Cross
universe u
variable {ι : Type u} {W : ι → Type u} [∀ i, Group (W i)] {pn : ι → ℕ}
    {a b p : ℕ} [Fact p.Prime] (D : ∀ i, InnerLayer.Test (W i) (pn i) a b)
    (large : 256*(b+1)^3 < a) (idx : Fin 3 → ι)
attribute [local instance] InnerLayer.Test.field InnerLayer.Test.char
set_option maxHeartbeats 940000

open Separation.Cover Subgroup
variable {G : Type u} [Group G] {C : ι → Type u} [∀ i, Group (C i)]
    {π : G →* ∀ i, C i} {z : ∀ i, W i →* C i}
    (d : Atlas π z pn a b)
variable [Finite G] [Fintype ι] [∀ i, Finite (W i)] [IsSolvable π.ker]

variable {D large d} (U : Menu D large d p)

open Short Tensor Mixed Soluble.Linear
variable {I : Type u} [Finite I] (σ : G →* Equiv.Perm I)
    {member : G → List G → Bool} (ok : ∀ g S, member g S = true ↔ g ∈ groupOf S)
    {N : ℕ} (bound : Nat.card I ≤ N)
def Live :=
  letI := Adic.perm σ (ZMod p)
  ∀ {V : Type u} [AddCommGroup V] [DistribMulAction G V] [Finite V],
    Section G (I → ZMod p) V → (∀ y : V, p • y = 0) →
    (∀ v, wordAct V (back π z ∘ (U.covered v).t) [0,1,2] = 0) →
    (∀ i, p ≠ pn i → Quiet π z (additiveRep G V) i) →
    (∃ i : Match pn p, ¬Quiet π z (additiveRep G V) i.val) → Gluing.Calls.Solver G V

def plan (h : Live U σ) : Adic.Prepared σ p a where
  tests := U.tests
  valid := U.valid
  solve := by
    letI := Adic.perm σ (ZMod p)
    intro V _ _ _ R pass
    have tor := prime_killed σ R
    by_cases s : IsSolvable (Image G V)
    · exact affine tor ((permutation σ (ZMod p) bound).section_of R) s ok
    exact h R tor (fun v => pass _ ⟨Sum.inl v,rfl⟩)
      (filtered U tor pass) ((active_iff U tor pass).mp s)

def absent (missing : ∀ i, p ≠ pn i) : Live U σ := by
  intro _ _ _ _ _ _ _ _ act
  exact False.elim (act.elim fun i _ => missing i.val i.property.symm)

end QIso.SliceLift

