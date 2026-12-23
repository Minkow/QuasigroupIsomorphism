import Quasigroup.CentralOrbitVolume
import Quasigroup.CentralOrbitCompare

/-! Construct the marker on the lifted orbit subgroup itself. The full inverse image of a unipotent subgroup can contain other primes. -/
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

variable [Finite G] (pg : IsPGroup p P)
    (st : ∀ u ∈ P, π s*u*(π s)⁻¹ ∈ P)
    (cm : ∀ h ∈ H, π s*h = h*π s)
    (nm : ∀ h ∈ H, ∀ u ∈ P, h*u*h⁻¹ ∈ P)

omit [Finite G] in
theorem stable_preimage {x : W} (a : ∀ u ∈ P, x*u*x⁻¹ ∈ P) (e : π t = x)
    (u : G) (m : u ∈ P.comap π) : t*u*t⁻¹ ∈ P.comap π := by
  change π (t*u*t⁻¹) ∈ P
  rw [map_mul,map_mul,map_inv,e]
  exact a (π u) m

def liftMarker (z : Central π.ker) (sur : Function.Surjective π) (pg : IsPGroup p P)
    (st : ∀ u ∈ P, π s*u*(π s)⁻¹ ∈ P) (cm : ∀ h ∈ H, π s*h = h*π s)
    (nm : ∀ h ∈ H, ∀ u ∈ P, h*u*h⁻¹ ∈ P) :
    Marker p (upper π H) (orbitPart s (P.comap π)) s := by
  have t := stable_preimage st (t := s) rfl
  have a := normal_orbitPart (s := s) rfl t
  have g : IsPGroup p ((P.comap π).map π) := by rwa [map_comap_eq_self_of_surjective sur]
  have b := centralizes z cm
  refine ⟨power z t g,rotation s _ a,fun u => (inv_mul_cancel_right (s*u.val) s).symm,
    orbit_mix a,b,?_⟩
  intro h u
  have n := stable_preimage (nm _ (inside (h⁻¹).property)) (t := (h⁻¹).val) rfl
  have m := normal_orbitPart (b h⁻¹) n _ u.property
  refine ⟨⟨_,m⟩,?_⟩
  change u.val*h.val = h.val*(h.val⁻¹*u.val*(h.val⁻¹)⁻¹)
  rw [inv_inv,←mul_assoc,mul_inv_cancel_left]

end QIso.CentralOrbit

