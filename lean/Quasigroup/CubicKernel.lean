import Quasigroup.CubicTurn

/-! The pointwise stabilizer of the image of a commuting
operator is normal. This converts a ratio test to a single test. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Planes
universe u v w z
variable {I : Type u} {K : Type v}

local notation "End" => AddMonoid.End
variable {M : Type z} [AddCommGroup M]
variable {A : Fin 3 × I → End M} {r : K → End M} {v : M} {a b : I} {p d : ℕ}

namespace PlanarSL
open Matrix Cross
variable [Field K] [Fintype I] [DecidableEq I] {c : I}

variable {G : Type*} [Group G] (ρ : G →* End M) (X : End M)

def hold : Subgroup G where
  carrier := {g | ρ g * X = X}
  one_mem' := by rw [Set.mem_setOf_eq,map_one,one_mul]
  mul_mem' {g h} a b := by
    change ρ (g*h)*X = X
    rw [map_mul,mul_assoc,show ρ h*X = X from b]; exact a
  inv_mem' {g} a := by
    change ρ g⁻¹*X = X
    calc
      _ = ρ g⁻¹*(ρ g*X) := congrArg _ (show ρ g*X = X from a).symm
      _ = X := by rw [←mul_assoc,←map_mul,inv_mul_cancel,map_one,one_mul]

theorem hold_normal (e : ∀ g, Commute (ρ g) X) : (hold ρ X).Normal := by
  constructor
  intro x h g
  change ρ (g*x*g⁻¹)*X = X
  rw [map_mul,map_mul,mul_assoc,(e g⁻¹).eq,←mul_assoc,mul_assoc (ρ g) (ρ x) X,
    show ρ x*X = X from h,(e g).eq,mul_assoc,←map_mul,mul_inv_cancel,map_one,mul_one]

theorem hold_ratio (g h : G) (z : (ρ g-ρ h)*X = 0) : h⁻¹*g ∈ hold ρ X := by
  rw [sub_mul,sub_eq_zero] at z
  change ρ (h⁻¹*g)*X = X
  rw [map_mul,mul_assoc,z,←mul_assoc,←map_mul,inv_mul_cancel,map_one,one_mul]

variable [Fact p.Prime] [CharP K p]

theorem one_plane (φ : SL K I →* End M) (x : a ≠ b) (y : c ≠ a) (z : c ≠ b)
    (comm : ∀ g, Commute (φ g) X)
    (zero : (φ (single a (turn K p))-φ (single b (turn K p)))*X = 0) :
    (φ (single a (turn K p))-1)*X = 0 := by
  haveI := hold_normal φ X comm
  have e := ratio_normal x y z (hold_ratio φ X _ _ zero)
  rw [sub_mul,one_mul,sub_eq_zero]
  exact (show single a (turn K p) ∈ hold φ X by rw [e]; trivial)

end PlanarSL
end QIso.Planes
