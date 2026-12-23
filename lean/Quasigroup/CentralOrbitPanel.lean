import Quasigroup.CentralOrbitMarker

/-! Data required on the natural group. There is no restriction on the order or prime factors of the central kernel. -/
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

structure Panel (p : ℕ) [Fact p.Prime] (H : Subgroup W) (J : Type v) (k : ℕ) where
  U : Fin 3 → J → Subgroup W
  a : Fin 3 → J → W
  power : ∀ i j, IsPGroup p (U i j)
  stable : ∀ i j, ∀ u ∈ U i j, a i j*u*(a i j)⁻¹ ∈ U i j
  fixed : ∀ i j, ∀ h ∈ H, a i j*h = h*a i j
  normal : ∀ i j, ∀ h ∈ H, ∀ u ∈ U i j, h*u*h⁻¹ ∈ U i j
  spans : ∀ i, H ≤ iSup (fun j => orbitPart (a i j) (U i j))
  apart : ∀ i l, i < l → ∀ j t, ∀ u ∈ U i t, a l j*u = u*a l j
  cost : ∀ i j, Nat.card (U i j) ≤ k

namespace Panel
variable {k : ℕ} {J : Type v} (b : Panel p H J k) {r : Fin 3 → J → G}
    (a : ∀ i j, π (r i j) = b.a i j)

def lifted (π : G →* W) (r : Fin 3 → J → G) (i : Fin 3) (j : J) :=
  orbitPart (r i j) ((b.U i j).comap π)

include z sur a in
theorem spans_up (i : Fin 3) : upper π H ≤ iSup (b.lifted π r i) := by
  apply least z
  rw [Subgroup.map_iSup]
  refine (b.spans i).trans (iSup_mono ?_)
  intro j
  rw [lifted,compare z sur,a]

include z a in
theorem apart_up (different : ∀ i l, i < l → ∀ j t, r i t*r l j = r l j*r i t)
    (i l : Fin 3) (il : i < l) (j t : J) (u : b.lifted π r i t) :
    r l j*u.val = u.val*r l j :=
  between z (different i l il j t) (by rw [a]; exact b.apart i l il j t) u

end Panel

end QIso.CentralOrbit

