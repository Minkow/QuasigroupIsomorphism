import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! The product decomposition has a canonical epimorphism.
Use the quotient by the subgroup projecting onto all large factors
for its first coordinate. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Separation
open Subgroup
universe u v w
variable {G : Type u} [Group G] {H K L T : Subgroup G}

variable {C : Type v} [Group C] (π : G →* C) (D : Subgroup G) [D.Normal]

def paired := (QuotientGroup.mk' D).prod π

theorem kernel : (paired π D).ker = D ⊓ π.ker := by
  ext g
  change (QuotientGroup.mk' D g,π g) = ((1 : G ⧸ D),1) ↔ g ∈ D ∧ π g = 1
  rw [Prod.mk.injEq,←MonoidHom.mem_ker,QuotientGroup.ker_mk']

variable (full : D.map π = ⊤)
include full

theorem onto : Function.Surjective (paired π D) := by
  rintro ⟨x,c⟩
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective D x
  have m : (π g)⁻¹*c ∈ D.map π := by rw [full]; exact mem_top _
  obtain ⟨u,h,e⟩ := m
  have k : QuotientGroup.mk' D u = 1 := (QuotientGroup.eq_one_iff _).mpr h
  refine ⟨g*u,Prod.ext ?_ ?_⟩
  · change QuotientGroup.mk' D (g*u) = _
    rw [map_mul,k,mul_one]
  change π (g*u) = c
  rw [map_mul,e,mul_inv_cancel_left]

theorem first_onto :
    Function.Surjective ((QuotientGroup.mk' D).comp π.ker.subtype) := by
  intro x
  obtain ⟨g,e⟩ := onto π D full (x,1)
  exact ⟨⟨g,congrArg Prod.snd e⟩,congrArg Prod.fst e⟩

theorem soluble [IsSolvable π.ker] : IsSolvable (G ⧸ D) :=
  solvable_of_surjective (first_onto π D full)

end QIso.Separation
