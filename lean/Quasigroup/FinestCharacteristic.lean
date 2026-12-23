import Quasigroup.CutPull

/-! The subgroup used for the restriction is the product of two characteristic subgroups of the input group. The definition uses neither coordinates nor a choice of flag. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
namespace QIso.Finest
open Subgroup
universe u v w
variable {G : Type u} [Group G] {p : ℕ}

def core (p : ℕ) (G : Type u) [Group G] :=
  sSup {H : Subgroup G | H.Normal ∧ IsPGroup p H}

def domain (p l : ℕ) (G : Type u) [Group G] :=
  Cut.residual (p^(l^2)) (⊤ : Subgroup G) ⊔ core p G

theorem core_invariant (p : ℕ) (G : Type u) [Group G] : (core p G).Characteristic := by
  apply characteristic_iff_le_comap.mpr
  intro e
  apply sSup_le
  rintro H ⟨n,pg⟩
  apply map_le_iff_le_comap.mp
  apply le_sSup
  exact ⟨n.map _ e.surjective,pg.of_equiv (H.equivMapOfInjective e.toMonoidHom e.injective)⟩

theorem domain_invariant (p l : ℕ) (G : Type u) [Group G] [Finite G] :
    (domain p l G).Characteristic := by
  apply characteristic_iff_map_le.mpr
  intro e
  rw [domain,Subgroup.map_sup]
  exact sup_le_sup (Cut.respected _ le_top) (characteristic_iff_map_le.mp (core_invariant p G) e)

variable {W : Type u} [Group W] [Finite G] [Finite W] {f : G →* W}

theorem preimage (l : ℕ) (onto : Function.Surjective f) (ker : f.ker = core p G) :
    (Cut.residual (p^(l^2)) (⊤ : Subgroup W)).comap f = domain p l G := by
  rw [←Cut.project_top _ onto,comap_map_eq,ker]
  rfl

end QIso.Finest

