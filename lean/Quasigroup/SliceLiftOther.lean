import Quasigroup.SliceLiftSame
import Quasigroup.SliceLiftForeign

/-! Every retained row of the other characteristics has a simultaneous test. We use the kernel of the local map, not the order of the ambient permutation module. -/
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
variable [Finite G] [Fintype ι] [∀ i, Finite (W i)]
abbrev send (π : G →* ∀ i, C i) (z : ∀ i, W i →* C i) (i : ι) :=
  (back π z).comp (localGroup π z i).subtype

include d large in
theorem other (i : ι) (ne : p ≠ pn i) : Nonempty (Foreign (send π z i) p a) := by
  let R := Classical.choice (d.factors i)
  haveI : Fact (pn i).Prime := ⟨d.primes i⟩
  have s := local_sur π z d.full d.perfect i
  have pg := d.pg i
  letI : DecidableEq (Fin R.m) := fun _ _ => Classical.propDecidable _
  have gen := normal_of_sites R.f (fourTest R.K (pn i)) R.sites
  have sz : Fintype.card (Sigma (J (Fin R.m))) = 4*R.m := by
    simp [Fintype.card_sigma,J,Four,Nat.mul_comm]
  have room : 46 ≤ Fintype.card (Sigma (J (Fin R.m))) := by
    have := ample R large
    omega
  exact foreign (send π z i) _ s pg (local_perfect π z i) R.f gen ne room
    (by rw [sz]; exact R.threshold)

end QIso.SliceLift

