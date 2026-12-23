import Quasigroup.SliceLiftShear
import Quasigroup.SliceLiftOther

/-! A single diagonal test per row of the other characteristics. There is no rank-46 or large-window hypothesis at this step. -/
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
include d in
theorem single (i : ι) (ne : p ≠ pn i) : Nonempty (Probe (send π z i) p a) := by
  let R := Classical.choice (d.factors i)
  haveI : Fact (pn i).Prime := ⟨d.primes i⟩
  have s := local_sur π z d.full d.perfect i
  have pg := d.pg i
  letI : DecidableEq (Fin R.m) := fun _ _ => Classical.propDecidable _
  have gen := normal_of_sites R.f (fourTest R.K (pn i)) R.sites
  have sz : Fintype.card (Sigma (J (Fin R.m))) = 4*R.m := by
    simp [Fintype.card_sigma,J,Four,Nat.mul_comm]
  have room : 3 ≤ Fintype.card (Sigma (J (Fin R.m))) := by
    have := R.large
    omega
  obtain ⟨u⟩ : Nonempty (Fin 3 ↪ Sigma (J (Fin R.m))) :=
    Function.Embedding.nonempty_of_card_le (by rwa [Fintype.card_fin])
  have r : u 0 ≠ u 1 := u.injective.ne (by decide)
  have e : u 0 ≠ u 2 := u.injective.ne (by decide)
  have w : u 2 ≠ u 1 := u.injective.ne (by decide)
  obtain ⟨x,lift⟩ := s (R.f (BlockTest.move R.K r 1))
  obtain ⟨h,_⟩ := shear (send π z i) _ s pg (local_perfect π z i) R.f gen ne
    (show a^8 < 2^(Fintype.card (Sigma (J (Fin R.m)))-2) by rw [sz];exact R.threshold) r e w x lift
  exact ⟨h⟩

end QIso.SliceLift

