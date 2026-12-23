import Quasigroup.CentralOrbitPanel

/-! Lift the entire panel and bound the elementary quotient from the visible unipotent group. No assumption on p-torsion in the center is made. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.CentralOrbit
open Moving Subgroup Separation Separation.Extension
universe u v w
variable {G : Type u} [Group G] {W : Type u} [Group W]
    {π : G →* W} {x y s t : G} {H P : Subgroup W}
    {p : ℕ} [Fact p.Prime]
set_option maxHeartbeats 770000

variable (z : Central π.ker) (sur : Function.Surjective π)

variable [Finite G] {k m : ℕ} {J : Type v} (b : Panel p H J k)
    {r : Fin 3 → J → G} (a : ∀ i j, π (r i j) = b.a i j)
    (different : ∀ i l, i < l → ∀ j t, r i t*r l j = r l j*r i t)

include z sur a in
def marked (i : Fin 3) (j : J) : Marker p (upper π H) (b.lifted π r i j) (r i j) :=
  liftMarker z sur (b.power i j) (by rw [a]; exact b.stable i j)
    (by rw [a]; exact b.fixed i j) (b.normal i j)

include z sur a in
theorem budget [Finite W] (i : Fin 3) (j : J) :
    Nat.card (Detector.Elementary.Quot p (b.lifted π r i j)) ≤ k :=
  (volume (marked z sur b a i j) z (P := b.U i j) (orbitPart_le ..)).trans (b.cost i j)

end QIso.CentralOrbit

