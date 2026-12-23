import Quasigroup.AxisWitnessChoose
import Quasigroup.AxisProductDesign

/-! Keep the original lifts on all matching rows. For a different characteristic, use one marked five-coordinate block inside the very same specified linear group. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.AxisWitness
open SliceLift
open Separation Planes.PlanarSL Cross
universe u
variable {ι : Type u} {W : ι → Type u} [∀ i, Group (W i)] {pn : ι → ℕ}
    {a b p : ℕ} [Fact p.Prime] (D : ∀ i, InnerLayer.Test (W i) (pn i) a b)
    (large : 256*(b+1)^3 < a) (idx : Fin 3 → ι)
attribute [local instance] InnerLayer.Test.field InnerLayer.Test.char
set_option maxHeartbeats 820000
set_option synthInstance.maxSize 15600
set_option synthInstance.maxHeartbeats 250000

open Separation.Cover Subgroup
variable {G : Type u} [Group G] {C : ι → Type u} [∀ i, Group (C i)]
    {π : G →* ∀ i, C i} {z : ∀ i, W i →* C i}
    (d : Atlas π z pn a b)
variable [Finite G] [Fintype ι] [∀ i, Finite (W i)]

abbrev MarkAt (i : Rest pn p) :=
  letI : DecidableEq (Fin (D i.val).m) := fun _ _ => Classical.propDecidable _
  Mark (send π z i.val) (localMap π z i.val) (D i.val).f p (pn i.val) a

include d in
theorem available (i : Rest pn p) : Nonempty (MarkAt D (π := π) (z := z) i) := by
  let R := D i.val
  haveI : Fact (pn i.val).Prime := ⟨d.primes i.val⟩
  letI : DecidableEq (Fin R.m) := fun _ _ => Classical.propDecidable _
  have gen := normal_of_sites R.f (fourTest R.K (pn i.val)) R.sites
  have sz : Fintype.card (Sigma (J (Fin R.m))) = 4*R.m := by
    simp [Fintype.card_sigma,J,Four,Nat.mul_comm]
  exact choose (send π z i.val) _ (local_sur π z d.full d.perfect i.val) (d.pg i.val)
    (local_perfect π z i.val) R.f gen i.property
    (by rw [sz]; exact R.threshold) (by rw [sz]; have := R.large; omega)

def atAxis (i : Rest pn p) : MarkAt D (π := π) (z := z) i :=
  Classical.choice (available D d i)

def atProbe (i : Rest pn p) : Probe (send π z i.val) p a :=
  letI : DecidableEq (Fin (D i.val).m) := fun _ _ => Classical.propDecidable _
  (atAxis D d i).probe

def menu (p : ℕ) [Fact p.Prime] : Menu D large d p where
  covered := (SliceLift.menu D large d p).covered
  rest i := atProbe D d i

theorem same_tests (v : Fin 3 → Match pn p) :
    (menu D large d p).test (.inl v) = (SliceLift.menu D large d p).test (.inl v) := rfl

theorem other_tests (i : Rest pn p) :
    (menu D large d p).test (.inr i) = diagonal (send π z i.val (atProbe D d i).x) := rfl

end QIso.AxisWitness

