import Supplement.Outer.Derived
import Supplement.AutomorphismClosure

/-!
# The graph action disappears on commutators

We do not require the two descriptions to be disjoint. For two
automorphisms the products in the two orders have a common description,
so their ratio is always direct.
-/
noncomputable section
set_option autoImplicit false
namespace QIso.Supplement.Outer
open Module Subgroup
universe v
variable {K V G : Type v} [Field K] [AddCommGroup V] [Module K V] [Group G]
  {ρ : G →* (V ≃ₗ[K] V)} {a b : MulAut (G ⧸ center G)}

abbrev Direct (ρ : G →* (V ≃ₗ[K] V)) := Carries ρ ρ
abbrev Reversed (ρ : G →* (V ≃ₗ[K] V)) := Carries (contragredient ρ) ρ

theorem direct_closed (ρ : G →* (V ≃ₗ[K] V)) : Closed (Direct ρ) :=
  ⟨Carries.id ρ,fun t u => t.comp u⟩

variable [FiniteDimensional K V]

theorem two_reversals (x : Reversed ρ a) (y : Reversed ρ b) : Direct ρ (a*b) := by
  have t := (x.comp y.dual).comp (Carries.bidual ρ)
  rwa [mul_one] at t

variable [Finite G]

theorem reverse_inv (x : Reversed ρ a) : Reversed ρ a⁻¹ := by
  have u := ((direct_closed ρ).inv (two_reversals x x)).comp x
  rwa [mul_inv_rev,mul_assoc,inv_mul_cancel,mul_one] at u

theorem direct_commutator (x : Realizes ρ a) (y : Realizes ρ b) : Direct ρ ⁅a,b⁆ := by
  rw [ratio]
  rcases x with x|x <;> rcases y with y|y
  · exact (x.comp y).comp ((direct_closed ρ).inv (y.comp x))
  · exact two_reversals (x.comp y) (reverse_inv (y.comp x.dual))
  · exact two_reversals (x.comp y.dual) (reverse_inv (y.comp x))
  exact (two_reversals x y).comp ((direct_closed ρ).inv (two_reversals y x))

theorem direct_series (all : ∀ a, Realizes ρ a) :
    ∀ a ∈ derivedSeries (MulAut (G ⧸ center G)) 1, Direct ρ a :=
  step (n := 0) (direct_closed ρ) (fun a _ => all a) (fun _ _ => direct_commutator)

end QIso.Supplement.Outer
